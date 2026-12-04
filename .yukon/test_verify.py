"""Offline harness regressions; mocked processes do not replace kernel verification."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import verify as verifier
from artifact import placeholder_artifact
from tracks import RISCV


TEMPLATE = "def cycleBound : Nat := 1 -- yukon:cycle-bound\n"
IMAGE = "sha256:" + "a" * 64
CYCLE_CLAIM = {"cycles": 1234567}


def populate(source):
    source.mkdir()
    (source / "RiscvMain.lean").write_text("-- candidate proof\n")
    (source / "claim.json").write_text(json.dumps(CYCLE_CLAIM))
    (source / "programs.json").write_bytes(placeholder_artifact("riscv").raw)


class ClaimTests(unittest.TestCase):
    def read(self, content):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "claim.json"
            path.write_text(content)
            return verifier.read_claim(path)

    def test_cycle_claim_is_exact_positive_bounded_integer(self):
        for cycles in (1, 1234567, 2**48):
            claim = self.read(json.dumps({"cycles": cycles}))
            self.assertEqual(claim, {"cycles": cycles})
            self.assertEqual(int(float(cycles)), cycles)
        for cycles in (0, -1, True, 1.0, "1", 2**48 + 1, None):
            with self.subTest(cycles=cycles), self.assertRaises(ValueError):
                self.read(json.dumps({"cycles": cycles}))

    def test_rejects_ambiguous_or_invalid_claims(self):
        for text in ('{"cycles":1,"cycles":2}', '{"cycles":NaN}', '{"cycles":Infinity}',
                     '{"numerator":1,"denominator":1}', '{"cycles":1,"score":0}',
                     '[]', '{}', ' ' * 4097):
            with self.subTest(content=text[:60]), self.assertRaises(ValueError):
                self.read(text)

    def test_specializes_only_the_fixed_cycle_bound(self):
        template = "def other : Nat := 1\n" + TEMPLATE
        expected = template.replace(":= 1 --", ":= 1234567 --")
        self.assertEqual(verifier.specialize_reference(template, CYCLE_CLAIM), expected)
        for invalid in (TEMPLATE * 2, TEMPLATE.replace("cycle-bound", "missing")):
            with self.assertRaises(ValueError):
                verifier.specialize_reference(invalid, CYCLE_CLAIM)

    def test_reference_template_uses_the_protected_contract(self):
        template = (verifier.ROOT / RISCV.template).read_text()
        self.assertIn("import Challenge", template)
        self.assertIn("import RiscvArtifact", template)
        self.assertIn("RiscvCertificate image cycleBound", template)
        self.assertEqual(verifier.specialize_reference(template, {"cycles": 987}),
                         template.replace(":= 1 -- yukon:cycle-bound", ":= 987 -- yukon:cycle-bound"))


class SurfaceTests(unittest.TestCase):
    def test_metadata_and_regular_source_allowlist(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "submission"
            populate(source)
            (source / "Helper.lean").write_text("-- helper\n")
            (source / ".Unused.lean").write_text("-- included in digest even when unused\n")
            (source / "README.md").write_text("notes\n")
            self.assertEqual(len(verifier.source_files(source, require_main=True)), 6)
            for name in ("untrusted.olean", "Artifact.json", ".hidden"):
                path = source / name
                path.touch()
                with self.assertRaises(ValueError):
                    verifier.source_files(source, require_main=True)
                path.unlink()
            (source / "Alias.lean").symlink_to(source / "RiscvMain.lean")
            with self.assertRaises(ValueError):
                verifier.source_files(source, require_main=True)

    def test_all_three_deliverables_are_required(self):
        for missing in ("RiscvMain.lean", "claim.json", "programs.json"):
            with self.subTest(missing=missing), tempfile.TemporaryDirectory() as directory:
                source = Path(directory) / "submission"
                populate(source)
                (source / missing).unlink()
                with self.assertRaises(ValueError):
                    verifier.source_files(source, require_main=True)

    def test_submission_size_is_bounded(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "submission"
            populate(source)
            with patch.object(verifier, "MAX_SUBMISSION_BYTES", 1), self.assertRaises(ValueError):
                verifier.source_files(source, require_main=True)


class ContractAndContainerTests(unittest.TestCase):
    def test_only_the_submitted_image_is_a_definition_hole(self):
        config = json.loads((verifier.ROOT / RISCV.comparator).read_text())
        self.assertEqual(config["definition_names"], ["HermiteSVP.RiscvChallenge.image"])
        self.assertEqual(set(config["theorem_names"]), {
            "HermiteSVP.RiscvChallenge.certificate", "HermiteSVP.RiscvChallenge.image_matches_artifact",
        })
        self.assertEqual(set(config["permitted_axioms"]), {"propext", "Quot.sound", "Classical.choice"})
        self.assertEqual(config["challenge_module"], RISCV.reference)
        self.assertEqual(config["solution_module"], RISCV.main)

    def test_reference_isolated_from_candidate_and_artifact_read_only(self):
        with patch.object(verifier.subprocess, "run") as run:
            run.return_value = subprocess.CompletedProcess([], 0)
            verifier.container(IMAGE, ["lake", "build", "+RiscvReference:olean"],
                               reference="/reference", artifact="/delivered",
                               build="/reference-build", writable_build=True)
        command = run.call_args_list[0].args[0]
        self.assertIn(
            "type=bind,src=/reference,dst=/workspace/.yukon/reference-generated/riscv,readonly", command,
        )
        self.assertIn("type=bind,src=/delivered,dst=/workspace/.yukon/generated/riscv,readonly", command)
        self.assertFalse(any("dst=/workspace/submission" in value for value in command))
        self.assertFalse(any("dst=/workspace/theorem" in value for value in command))
        self.assertIn("--network=none", command)
        self.assertIn("--read-only", command)
        self.assertIn("--cap-drop=ALL", command)

    def test_timeout_stops_the_container(self):
        with patch.object(verifier.subprocess, "run") as run:
            run.side_effect = [
                subprocess.TimeoutExpired(["docker", "run"], 900),
                subprocess.CompletedProcess(["docker", "rm"], 0),
            ]
            with self.assertRaises(subprocess.TimeoutExpired):
                verifier.container(IMAGE, ["lake", "build", "+RiscvMain:olean"])
        command = run.call_args_list[0].args[0]
        cleanup = run.call_args_list[1].args[0]
        self.assertEqual(cleanup[:3], ["docker", "rm", "--force"])
        self.assertEqual(cleanup[3], command[command.index("--name") + 1])

    def test_unavailable_runner_removes_stale_score(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / ".yukon/riscv").mkdir(parents=True)
            populate(root / "submission-riscv")
            for name in ("accepted.json", "score.json"):
                (root / ".yukon/riscv" / name).write_text('{"score":0}\n')
            with patch.object(verifier, "ROOT", root), patch.object(
                verifier, "prerequisites", side_effect=RuntimeError("unsupported runner")
            ), self.assertRaises(RuntimeError):
                verifier.verify()
            self.assertFalse((root / ".yukon/riscv/score.json").exists())
            self.assertFalse((root / ".yukon/riscv/accepted.json").exists())


class AcceptanceTests(unittest.TestCase):
    STAGES = ["template", "reference-build", "reference-export", "build", "export", "comparator"]

    def run_fixture(self, failure=None, fingerprint="fixed", scored=False,
                    missing=False, receipt_track="riscv"):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            state = root / RISCV.state
            state.mkdir(parents=True)
            if not missing:
                populate(root / RISCV.source)
            (state / "image.json").write_text(json.dumps({
                "track": receipt_track, "image": IMAGE, "fingerprint": "fixed",
            }))
            accepted = state / "accepted.json"
            score = state / "score.json"
            accepted.write_text('{"accepted":true}\n')
            score.write_text('{"score":0}\n')
            expected = verifier.specialize_reference(TEMPLATE, CYCLE_CLAIM)
            stages = []
            reference_build = shared_artifact = None

            def container(_image, command, **kwargs):
                nonlocal reference_build, shared_artifact
                self.assertEqual(kwargs["track"], "riscv")
                if command[0] == "cat":
                    stage = "template"
                elif command[0] == "lake":
                    stage = "reference-build" if f"+{RISCV.reference}:olean" in command else "build"
                else:
                    stage = "reference-export" if command[-1] == RISCV.reference else "export"
                stages.append(stage)
                if stage == failure:
                    raise subprocess.CalledProcessError(1, command)
                if stage == "template":
                    self.assertEqual(command, ["cat", f"/opt/{RISCV.reference}.lean.in"])
                    return subprocess.CompletedProcess(command, 0, stdout=TEMPLATE.encode())
                artifact_file = kwargs["artifact"] / f"{RISCV.artifact}.lean"
                self.assertEqual(artifact_file.read_text(), placeholder_artifact("riscv").lean_source())
                self.assertEqual(artifact_file.stat().st_mode & 0o222, 0)
                if shared_artifact is None:
                    shared_artifact = artifact_file
                self.assertEqual(shared_artifact, artifact_file)
                if stage.startswith("reference-"):
                    self.assertNotIn("source", kwargs)
                    self.assertEqual((kwargs["reference"] / f"{RISCV.reference}.lean").read_text(), expected)
                    reference_build = kwargs["build"]
                else:
                    self.assertNotIn("reference", kwargs)
                    self.assertNotEqual(kwargs["build"], reference_build)
                    self.assertEqual(verifier.read_claim(kwargs["source"] / "claim.json"), CYCLE_CLAIM)
                if "stdout" in kwargs:
                    kwargs["stdout"].write(b"fixture export")

            def comparator(command, **kwargs):
                self.assertIn("--challenge-from-export", command)
                self.assertIn("--solution-from-export", command)
                self.assertNotIn("--inadvisably-no-sandbox", command)
                self.assertEqual(command[command.index("--config") + 1], str(root / RISCV.comparator))
                stages.append("comparator")
                if failure == "comparator":
                    raise subprocess.CalledProcessError(1, command)

            with patch.object(verifier, "ROOT", root), patch.object(verifier, "prerequisites"), \
                 patch.object(verifier, "fingerprint", return_value=fingerprint), \
                 patch.object(verifier, "container", side_effect=container), \
                 patch.object(verifier.subprocess, "run", side_effect=comparator):
                run = verifier.benchmark if scored else verifier.verify
                if failure or fingerprint != "fixed" or missing or receipt_track != "riscv":
                    with self.assertRaises((RuntimeError, ValueError, subprocess.CalledProcessError)):
                        run("riscv")
                    self.assertFalse(accepted.exists())
                    self.assertFalse(score.exists())
                else:
                    result = run("riscv")
                    receipt = json.loads(accepted.read_text())
                    self.assertTrue(receipt["accepted"])
                    self.assertEqual(receipt["bound"], CYCLE_CLAIM)
                    self.assertEqual(receipt["track"], "riscv")
                    self.assertEqual(receipt["program_sha256"], placeholder_artifact("riscv").digest)
                    self.assertEqual(receipt["program_bytes"], 4)
                    self.assertEqual(len(receipt["artifact_source_sha256"]), 64)
                    if scored:
                        self.assertEqual(result["score"], CYCLE_CLAIM["cycles"])
                        self.assertEqual(result["metrics"]["certifiedCycles"], CYCLE_CLAIM["cycles"])
                        self.assertEqual(result["metrics"]["programBytes"], receipt["program_bytes"])
                        self.assertEqual(result["metrics"]["program_sha256"], receipt["program_sha256"])
                        self.assertEqual(json.loads(score.read_text()), result)
                    else:
                        self.assertEqual(receipt, result)
                        self.assertFalse(score.exists())
            return stages

    def test_acceptance_requires_both_independent_builds_and_comparator(self):
        self.assertEqual(self.run_fixture(), self.STAGES)

    def test_every_failed_stage_removes_stale_acceptance_and_score(self):
        for stage in self.STAGES:
            with self.subTest(stage=stage):
                self.run_fixture(failure=stage, scored=True)

    def test_changed_trusted_inputs_reject_before_build(self):
        self.assertEqual(self.run_fixture(fingerprint="changed"), [])

    def test_scoring_requires_a_fresh_acceptance(self):
        self.assertEqual(self.run_fixture(scored=True), self.STAGES)

    def test_missing_submission_fails_without_score(self):
        self.assertEqual(self.run_fixture(missing=True, scored=True), [])

    def test_other_track_setup_receipt_cannot_be_reused(self):
        self.assertEqual(self.run_fixture(receipt_track="unknown", scored=True), [])


if __name__ == "__main__":
    unittest.main()
