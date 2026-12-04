"""Offline harness regressions; mocked processes do not replace kernel verification."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import verify as verifier
from artifact import placeholder_artifact
from tracks import DOCKER_TRACK, TRACKS, get_track

TRACK = get_track("dim-1024")


TEMPLATE = ("def cycleBound : Nat := 1 -- yukon:cycle-bound\n"
            "theorem certificate : RiscvDimensionCertificate 2 image cycleBound := by -- yukon:dimension\n")
IMAGE = "sha256:" + "a" * 64
CYCLE_CLAIM = {"cycles": 1234567}


def populate(source):
    source.mkdir(parents=True)
    (source / "RiscvMain.lean").write_text("-- candidate proof\n")
    (source / "claim.json").write_text(json.dumps(CYCLE_CLAIM))
    (source / "programs.json").write_bytes(placeholder_artifact().raw)


class ClaimTests(unittest.TestCase):
    def read(self, content):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "claim.json"
            path.write_text(content)
            return verifier.read_claim(path, TRACK.name)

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
                     '{"numerator":1,"denominator":1}', '{"cycles":1,"score":0}', '{"cycles":1,"dimension":2}',
                     '[]', '{}', ' ' * 4097):
            with self.subTest(content=text[:60]), self.assertRaises(ValueError):
                self.read(text)

    def test_trusted_reference_binds_dimension_and_cycles(self):
        template = "def other : Nat := 1\n" + TEMPLATE
        for dimension in (2, 8, 9, 512, 1024):
            track = f"dim-{dimension}"
            expected = template.replace("Certificate 2 image", f"Certificate {dimension} image")
            expected = expected.replace(":= 1 --", ":= 1234567 --")
            self.assertEqual(verifier.specialize_reference(template, CYCLE_CLAIM, track), expected)
        for invalid in (TEMPLATE * 2, TEMPLATE.replace("cycle-bound", "missing"),
                        TEMPLATE.replace("-- yukon:dimension", "-- missing")):
            with self.assertRaises(ValueError):
                verifier.specialize_reference(invalid, CYCLE_CLAIM, TRACK.name)

    def test_reference_template_uses_the_protected_contract(self):
        template = (verifier.ROOT / TRACK.template).read_text()
        self.assertIn("import Challenge", template)
        self.assertIn("import RiscvArtifact", template)
        reference = verifier.specialize_reference(template, {"cycles": 987}, TRACK.name)
        self.assertIn("RiscvDimensionCertificate 1024 image cycleBound", reference)
        self.assertIn("def cycleBound : Nat := 987 -- yukon:cycle-bound", reference)

    def test_selector_only_accepts_canonical_in_range_dimensions(self):
        self.assertEqual(list(TRACKS), [f"dim-{n}" for n in range(2, 1025)])
        for selector in ("riscv", "dim-1", "dim-1025", "dim-02", "dim-₂", "dim-+2", "../dim-2"):
            with self.subTest(selector=selector), self.assertRaises(ValueError):
                get_track(selector)


class SurfaceTests(unittest.TestCase):
    def test_metadata_and_regular_source_allowlist(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "submission"
            populate(source)
            (source / "Helper.lean").write_text("-- helper\n")
            (source / ".Unused.lean").write_text("-- included in digest even when unused\n")
            (source / "README.md").write_text("notes\n")
            self.assertEqual(len(verifier.source_files(source, require_main=True, track=TRACK.name)), 6)
            for name in ("untrusted.olean", "Artifact.json", ".hidden"):
                path = source / name
                path.touch()
                with self.assertRaises(ValueError):
                    verifier.source_files(source, require_main=True, track=TRACK.name)
                path.unlink()
            (source / "Alias.lean").symlink_to(source / "RiscvMain.lean")
            with self.assertRaises(ValueError):
                verifier.source_files(source, require_main=True, track=TRACK.name)

    def test_all_three_deliverables_are_required(self):
        for missing in ("RiscvMain.lean", "claim.json", "programs.json"):
            with self.subTest(missing=missing), tempfile.TemporaryDirectory() as directory:
                source = Path(directory) / "submission"
                populate(source)
                (source / missing).unlink()
                with self.assertRaises(ValueError):
                    verifier.source_files(source, require_main=True, track=TRACK.name)

    def test_submission_size_is_bounded(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "submission"
            populate(source)
            with patch.object(verifier, "MAX_SUBMISSION_BYTES", 1), self.assertRaises(ValueError):
                verifier.source_files(source, require_main=True, track=TRACK.name)


class ContractAndContainerTests(unittest.TestCase):
    def test_only_the_submitted_image_is_a_definition_hole(self):
        config = json.loads((verifier.ROOT / TRACK.comparator).read_text())
        self.assertEqual(config["definition_names"], ["HermiteSVP.RiscvChallenge.image"])
        self.assertEqual(set(config["theorem_names"]), {
            "HermiteSVP.RiscvChallenge.certificate", "HermiteSVP.RiscvChallenge.image_matches_artifact",
        })
        self.assertEqual(set(config["permitted_axioms"]), {"propext", "Quot.sound", "Classical.choice"})
        self.assertEqual(config["challenge_module"], TRACK.reference)
        self.assertEqual(config["solution_module"], TRACK.main)

    def test_reference_isolated_from_candidate_and_artifact_read_only(self):
        with patch.object(verifier.subprocess, "run") as run:
            run.return_value = subprocess.CompletedProcess([], 0)
            verifier.container(IMAGE, ["lake", "build", "+RiscvReference:olean"],
                               reference="/reference", artifact="/delivered",
                               build="/reference-build", writable_build=True, track=TRACK.name)
        command = run.call_args_list[0].args[0]
        self.assertIn(
            f"type=bind,src=/reference,dst=/workspace/{DOCKER_TRACK.reference_generated},readonly", command,
        )
        self.assertIn(f"type=bind,src=/delivered,dst=/workspace/{DOCKER_TRACK.generated},readonly", command)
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
                verifier.container(IMAGE, ["lake", "build", "+RiscvMain:olean"], track=TRACK.name)
        command = run.call_args_list[0].args[0]
        cleanup = run.call_args_list[1].args[0]
        self.assertEqual(cleanup[:3], ["docker", "rm", "--force"])
        self.assertEqual(cleanup[3], command[command.index("--name") + 1])

    def test_unavailable_runner_removes_stale_score(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / TRACK.state).mkdir(parents=True)
            populate(root / TRACK.source)
            for path in (root / TRACK.state / "accepted.json", root / TRACK.score):
                path.write_text('{"score":0}\n')
            other_score = root / get_track("dim-2").score
            other_score.parent.mkdir(parents=True)
            other_score.write_text('{"score":100}\n')
            with patch.object(verifier, "ROOT", root), patch.object(
                verifier, "prerequisites", side_effect=RuntimeError("unsupported runner")
            ), self.assertRaises(RuntimeError):
                verifier.verify(TRACK.name)
            self.assertFalse((root / TRACK.score).exists())
            self.assertFalse((root / TRACK.state / "accepted.json").exists())
            self.assertTrue(other_score.exists())

    def test_setup_can_prepare_an_empty_track_without_a_submission(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with patch.object(verifier, "ROOT", root), patch.object(
                verifier, "prerequisites", side_effect=RuntimeError("unsupported runner")
            ) as prereqs, self.assertRaisesRegex(RuntimeError, "unsupported runner"):
                verifier.setup(TRACK.name)
            prereqs.assert_called_once()
            self.assertTrue((root / TRACK.source).is_dir())
            self.assertFalse((root / TRACK.score).exists())


class AcceptanceTests(unittest.TestCase):
    STAGES = ["template", "reference-build", "reference-export", "build", "export", "comparator"]

    def run_fixture(self, failure=None, fingerprint="fixed", scored=False,
                    missing=False, receipt_track=TRACK.name):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            state = root / TRACK.state
            state.mkdir(parents=True)
            if not missing:
                populate(root / TRACK.source)
            (state / "image.json").write_text(json.dumps({
                "track": receipt_track, "image": IMAGE, "fingerprint": "fixed",
            }))
            accepted = state / "accepted.json"
            score = root / TRACK.score
            accepted.write_text('{"accepted":true}\n')
            score.write_text('{"score":0}\n')
            expected = verifier.specialize_reference(TEMPLATE, CYCLE_CLAIM, TRACK.name)
            stages = []
            reference_build = shared_artifact = None

            def container(_image, command, **kwargs):
                nonlocal reference_build, shared_artifact
                self.assertEqual(kwargs["track"], TRACK.name)
                if command[0] == "cat":
                    stage = "template"
                elif command[0] == "lake":
                    stage = "reference-build" if f"+{TRACK.reference}:olean" in command else "build"
                else:
                    stage = "reference-export" if command[-1] == TRACK.reference else "export"
                stages.append(stage)
                if stage == failure:
                    raise subprocess.CalledProcessError(1, command)
                if stage == "template":
                    self.assertEqual(command, ["cat", f"/opt/{TRACK.reference}.lean.in"])
                    return subprocess.CompletedProcess(command, 0, stdout=TEMPLATE.encode())
                artifact_file = kwargs["artifact"] / f"{TRACK.artifact}.lean"
                self.assertEqual(artifact_file.read_text(), placeholder_artifact().lean_source(TRACK.name))
                self.assertEqual(artifact_file.stat().st_mode & 0o222, 0)
                if shared_artifact is None:
                    shared_artifact = artifact_file
                self.assertEqual(shared_artifact, artifact_file)
                if stage.startswith("reference-"):
                    self.assertNotIn("source", kwargs)
                    self.assertEqual((kwargs["reference"] / f"{TRACK.reference}.lean").read_text(), expected)
                    reference_build = kwargs["build"]
                else:
                    self.assertNotIn("reference", kwargs)
                    self.assertNotEqual(kwargs["build"], reference_build)
                    self.assertEqual(verifier.read_claim(kwargs["source"] / "claim.json", TRACK.name), CYCLE_CLAIM)
                if "stdout" in kwargs:
                    kwargs["stdout"].write(b"fixture export")

            def comparator(command, **kwargs):
                self.assertIn("--challenge-from-export", command)
                self.assertIn("--solution-from-export", command)
                self.assertNotIn("--inadvisably-no-sandbox", command)
                self.assertEqual(command[command.index("--config") + 1], str(root / TRACK.comparator))
                stages.append("comparator")
                if failure == "comparator":
                    raise subprocess.CalledProcessError(1, command)

            with patch.object(verifier, "ROOT", root), patch.object(verifier, "prerequisites"), \
                 patch.object(verifier, "fingerprint", return_value=fingerprint), \
                 patch.object(verifier, "container", side_effect=container), \
                 patch.object(verifier.subprocess, "run", side_effect=comparator):
                run = verifier.benchmark if scored else verifier.verify
                if failure or fingerprint != "fixed" or missing or receipt_track != TRACK.name:
                    with self.assertRaises((RuntimeError, ValueError, subprocess.CalledProcessError)):
                        run(TRACK.name)
                    self.assertFalse(accepted.exists())
                    self.assertFalse(score.exists())
                else:
                    result = run(TRACK.name)
                    receipt = json.loads(accepted.read_text())
                    self.assertTrue(receipt["accepted"])
                    self.assertEqual(receipt["bound"], CYCLE_CLAIM)
                    self.assertEqual(receipt["track"], TRACK.name)
                    self.assertEqual(receipt["dimension"], TRACK.dimension)
                    self.assertEqual(receipt["program_sha256"], placeholder_artifact().digest)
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
        self.assertEqual(self.run_fixture(receipt_track="dim-2", scored=True), [])


if __name__ == "__main__":
    unittest.main()
