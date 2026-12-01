"""Offline harness regressions; mocked processes do not replace kernel verification."""

from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import verify as verifier
from artifact import placeholder_artifact
from tracks import TRACKS, get_track


TEMPLATE = (
    "def exponentNumerator : Nat := 2 -- yukon:exponent-numerator\n"
    "def exponentDenominator : Nat := 1 -- yukon:exponent-denominator\n"
)
IMAGE = "sha256:" + "a" * 64


def populate(source, track="turing"):
    source.mkdir()
    (source / (get_track(track).main + ".lean")).write_text("-- candidate proof\n")
    claim = {"numerator": 29, "denominator": 100} if track == "turing" else {"cycles": 1234567}
    (source / "claim.json").write_text(json.dumps(claim))
    (source / "programs.json").write_bytes(placeholder_artifact(track).raw)


class ClaimTests(unittest.TestCase):
    def read(self, content, track="turing"):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "claim.json"
            path.write_text(content)
            return verifier.read_claim(path, track)

    def test_riscv_cycle_claim_is_exact_positive_bounded_integer(self):
        for cycles in (1, 1234567, 2**48):
            claim = self.read(json.dumps({"cycles": cycles}), "riscv")
            self.assertEqual(verifier.bound_score(claim, "riscv"), cycles)
            self.assertEqual(int(float(cycles)), cycles)
        for cycles in (0, -1, True, 1.0, "1", 2**48 + 1, None):
            with self.subTest(cycles=cycles), self.assertRaises(ValueError):
                self.read(json.dumps({"cycles": cycles}), "riscv")
        for text in ('{"cycles":1,"cycles":2}', '{"cycles":NaN}',
                     '{"numerator":1,"denominator":1}', '{"cycles":1,"score":0}'):
            with self.assertRaises(ValueError):
                self.read(text, "riscv")
        with self.assertRaises(ValueError):
            self.read('{"cycles":1}', "turing")

    def test_zero_and_subunit_exponents_are_admitted(self):
        for numerator in (0, 29, 10**18):
            self.assertEqual(self.read(json.dumps({"numerator": numerator, "denominator": 100})),
                             {"numerator": numerator, "denominator": 100})

    def test_rejects_ambiguous_or_invalid_claims(self):
        invalid = [
            '{"numerator": 2, "numerator": 1, "denominator": 1}',
            '{"numerator": true, "denominator": 1}',
            '{"numerator": 2.0, "denominator": 1}',
            '{"numerator": "2", "denominator": 1}',
            '{"numerator": NaN, "denominator": 1}',
            '{"numerator": Infinity, "denominator": 1}',
            '{"numerator": 2, "denominator": 0}',
            '{"numerator": -1, "denominator": 1}',
            '{"numerator": 1000000000000000001, "denominator": 1}',
            '{"numerator": 2}', '{"numerator": 2, "denominator": 1, "score": 0}',
            '[]', '{"numerator":"2\\naxiom cheat : False","denominator":1}', ' ' * 4097,
        ]
        for content in invalid:
            with self.subTest(content=content[:60]), self.assertRaises(ValueError):
                self.read(content)

    def test_specializes_only_the_fixed_numeric_definitions(self):
        claim = {"numerator": 29, "denominator": 100}
        expected = TEMPLATE.replace(":= 2 --", ":= 29 --").replace(":= 1 --", ":= 100 --")
        self.assertEqual(verifier.specialize_reference(TEMPLATE, claim), expected)
        for template in (TEMPLATE * 2, TEMPLATE.replace("exponent-numerator", "missing")):
            with self.assertRaises(ValueError):
                verifier.specialize_reference(template, claim)

    def test_reference_template_uses_the_protected_contract(self):
        path = Path(__file__).parent / "TuringReference.lean.in"
        template = path.read_text()
        self.assertIn("import Challenge", template)
        self.assertIn("import TuringArtifact", template)
        self.assertIn("theorem certificate : Certificate program exponent", template)
        specialized = verifier.specialize_reference(template, {"numerator": 29, "denominator": 100})
        self.assertEqual(specialized, template.replace(
            ":= 2 -- yukon:exponent-numerator", ":= 29 -- yukon:exponent-numerator"
        ).replace(
            ":= 1 -- yukon:exponent-denominator", ":= 100 -- yukon:exponent-denominator"
        ))
        riscv = (Path(__file__).parent / "RiscvReference.lean.in").read_text()
        self.assertIn("RiscvCertificate image cycleBound", riscv)
        self.assertEqual(verifier.specialize_reference(riscv, {"cycles": 987}, "riscv"),
                         riscv.replace(":= 1 -- yukon:cycle-bound", ":= 987 -- yukon:cycle-bound"))
        with self.assertRaises(ValueError):
            verifier.specialize_reference(riscv, {"numerator": 1, "denominator": 1}, "turing")

    def test_rounding_never_improves_the_proved_exponent(self):
        for numerator, denominator in [(0, 1), (29, 100), (1, 3), (10**18, 10**18 - 1)]:
            claim = {"numerator": numerator, "denominator": denominator}
            score = verifier.bound_score(claim)
            exact = Fraction(numerator, denominator)
            self.assertGreaterEqual(Fraction.from_float(score), exact)
            self.assertLess(Fraction.from_float(math.nextafter(score, -math.inf)), exact)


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
            (source / "Alias.lean").symlink_to(source / "TuringMain.lean")
            with self.assertRaises(ValueError):
                verifier.source_files(source, require_main=True)

    def test_all_three_deliverables_are_required(self):
        for missing in ("TuringMain.lean", "claim.json", "programs.json"):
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
    def test_only_the_submitted_program_is_a_definition_hole(self):
        for name, namespace, field in (("turing", "HermiteSVP.Challenge", "program"),
                                       ("riscv", "HermiteSVP.RiscvChallenge", "image")):
            track = get_track(name)
            config = json.loads((verifier.ROOT / track.comparator).read_text())
            self.assertEqual(config["definition_names"], [f"{namespace}.{field}"])
            self.assertEqual(set(config["theorem_names"]), {
                f"{namespace}.certificate", f"{namespace}.{field}_matches_artifact",
            })
            self.assertEqual(set(config["permitted_axioms"]), {"propext", "Quot.sound", "Classical.choice"})
            self.assertNotIn("sorryAx", config["permitted_axioms"])
            self.assertEqual(config["challenge_module"], track.reference)
            self.assertEqual(config["solution_module"], track.main)

    def test_reference_isolated_from_candidate_and_artifact_read_only(self):
        with patch.object(verifier.subprocess, "run") as run:
            run.return_value = subprocess.CompletedProcess([], 0)
            verifier.container(IMAGE, ["lake", "build", "+TuringReference:olean"],
                               reference="/reference", artifact="/delivered",
                               build="/reference-build", writable_build=True)
        command = run.call_args_list[0].args[0]
        self.assertIn(
            "type=bind,src=/reference,dst=/workspace/.yukon/reference-generated/turing,readonly", command,
        )
        self.assertIn("type=bind,src=/delivered,dst=/workspace/.yukon/generated/turing,readonly", command)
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
                verifier.container(IMAGE, ["lake", "build", "+TuringMain:olean"])
        command = run.call_args_list[0].args[0]
        cleanup = run.call_args_list[1].args[0]
        self.assertEqual(cleanup[:3], ["docker", "rm", "--force"])
        self.assertEqual(cleanup[3], command[command.index("--name") + 1])

    def test_unavailable_runner_removes_stale_score(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / ".yukon/turing").mkdir(parents=True)
            populate(root / "submission-turing")
            for name in ("accepted.json", "score.json"):
                (root / ".yukon/turing" / name).write_text('{"score":0}\n')
            with patch.object(verifier, "ROOT", root), patch.object(
                verifier, "prerequisites", side_effect=RuntimeError("unsupported runner")
            ), self.assertRaises(RuntimeError):
                verifier.verify()
            self.assertFalse((root / ".yukon/turing/score.json").exists())
            self.assertFalse((root / ".yukon/turing/accepted.json").exists())


class AcceptanceTests(unittest.TestCase):
    STAGES = ["template", "reference-build", "reference-export", "build", "export", "comparator"]

    def run_fixture(self, failure=None, fingerprint="fixed", scored=False, track="turing",
                    missing=False, receipt_track=None):
        with tempfile.TemporaryDirectory() as temporary:
            selected = get_track(track)
            root = Path(temporary)
            state = root / selected.state
            state.mkdir(parents=True)
            if not missing:
                populate(root / selected.source, track)
            (state / "image.json").write_text(json.dumps({
                "track": receipt_track or track, "image": IMAGE, "fingerprint": "fixed",
            }))
            sibling = root / get_track("riscv" if track == "turing" else "turing").state
            sibling.mkdir()
            (sibling / "score.json").write_text('{"score":42}\n')
            accepted = state / "accepted.json"
            score = state / "score.json"
            accepted.write_text('{"accepted":true}\n')
            score.write_text('{"score":0}\n')
            claim = {"numerator": 29, "denominator": 100} if track == "turing" else {"cycles": 1234567}
            template = TEMPLATE if track == "turing" else "def cycleBound : Nat := 1 -- yukon:cycle-bound\n"
            expected = verifier.specialize_reference(template, claim, track)
            stages = []
            reference_build = shared_artifact = None

            def container(_image, command, **kwargs):
                nonlocal reference_build, shared_artifact
                self.assertEqual(kwargs["track"], track)
                if command[0] == "cat":
                    stage = "template"
                elif command[0] == "lake":
                    stage = "reference-build" if f"+{selected.reference}:olean" in command else "build"
                else:
                    stage = "reference-export" if command[-1] == selected.reference else "export"
                stages.append(stage)
                if stage == failure:
                    raise subprocess.CalledProcessError(1, command)
                if stage == "template":
                    self.assertEqual(command, ["cat", f"/opt/{selected.reference}.lean.in"])
                    return subprocess.CompletedProcess(command, 0, stdout=template.encode())
                artifact_file = kwargs["artifact"] / f"{selected.artifact}.lean"
                self.assertEqual(artifact_file.read_text(), placeholder_artifact(track).lean_source())
                self.assertEqual(artifact_file.stat().st_mode & 0o222, 0)
                if shared_artifact is None:
                    shared_artifact = artifact_file
                self.assertEqual(shared_artifact, artifact_file)
                if stage.startswith("reference-"):
                    self.assertNotIn("source", kwargs)
                    self.assertEqual((kwargs["reference"] / f"{selected.reference}.lean").read_text(), expected)
                    reference_build = kwargs["build"]
                else:
                    self.assertNotIn("reference", kwargs)
                    self.assertNotEqual(kwargs["build"], reference_build)
                    self.assertEqual(verifier.read_claim(kwargs["source"] / "claim.json", track), claim)
                if "stdout" in kwargs:
                    kwargs["stdout"].write(b"fixture export")

            def comparator(command, **kwargs):
                self.assertIn("--challenge-from-export", command)
                self.assertIn("--solution-from-export", command)
                self.assertNotIn("--inadvisably-no-sandbox", command)
                self.assertEqual(command[command.index("--config") + 1], str(root / selected.comparator))
                stages.append("comparator")
                if failure == "comparator":
                    raise subprocess.CalledProcessError(1, command)

            with patch.object(verifier, "ROOT", root), patch.object(verifier, "prerequisites"), \
                 patch.object(verifier, "fingerprint", return_value=fingerprint), \
                 patch.object(verifier, "container", side_effect=container), \
                 patch.object(verifier.subprocess, "run", side_effect=comparator):
                run = verifier.benchmark if scored else verifier.verify
                if failure or fingerprint != "fixed" or missing or receipt_track:
                    with self.assertRaises((RuntimeError, ValueError, subprocess.CalledProcessError)):
                        run(track)
                    self.assertFalse(accepted.exists())
                    self.assertFalse(score.exists())
                else:
                    result = run(track)
                    receipt = json.loads(accepted.read_text())
                    self.assertTrue(receipt["accepted"])
                    self.assertEqual(receipt["bound"], claim)
                    self.assertEqual(receipt["track"], track)
                    self.assertEqual(receipt["program_sha256"], placeholder_artifact(track).digest)
                    self.assertEqual(receipt["program_states" if track == "turing" else "program_bytes"],
                                     1 if track == "turing" else 4)
                    self.assertEqual(len(receipt["artifact_source_sha256"]), 64)
                    if scored:
                        self.assertEqual(result["score"], verifier.bound_score(claim, track))
                        self.assertEqual(result["metrics"]["program_sha256"], receipt["program_sha256"])
                        self.assertEqual(json.loads(score.read_text()), result)
                    else:
                        self.assertEqual(receipt, result)
                        self.assertFalse(score.exists())
                self.assertEqual((sibling / "score.json").read_text(), '{"score":42}\n')
            return stages

    def test_acceptance_requires_both_independent_builds_and_comparator(self):
        for track in TRACKS:
            self.assertEqual(self.run_fixture(track=track), self.STAGES)

    def test_every_failed_stage_removes_stale_acceptance_and_score(self):
        for track in TRACKS:
            for stage in self.STAGES:
                with self.subTest(stage=stage, track=track):
                    self.run_fixture(failure=stage, scored=True, track=track)

    def test_changed_trusted_inputs_reject_before_build(self):
        for track in TRACKS:
            self.assertEqual(self.run_fixture(fingerprint="changed", track=track), [])

    def test_scoring_requires_a_fresh_acceptance(self):
        for track in TRACKS:
            self.assertEqual(self.run_fixture(scored=True, track=track), self.STAGES)

    def test_missing_submission_fails_without_score_for_either_track(self):
        for track in TRACKS:
            self.assertEqual(self.run_fixture(missing=True, scored=True, track=track), [])

    def test_other_track_setup_receipt_cannot_be_reused(self):
        for track in TRACKS:
            other = "riscv" if track == "turing" else "turing"
            self.assertEqual(self.run_fixture(track=track, receipt_track=other, scored=True), [])


if __name__ == "__main__":
    unittest.main()
