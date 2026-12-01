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


TEMPLATE = (
    "def exponentNumerator : Nat := 2 -- yukon:exponent-numerator\n"
    "def exponentDenominator : Nat := 1 -- yukon:exponent-denominator\n"
)
IMAGE = "sha256:" + "a" * 64


def populate(source):
    source.mkdir()
    (source / "Main.lean").write_text("-- candidate proof\n")
    (source / "claim.json").write_text('{"numerator": 29, "denominator": 100}\n')
    (source / "programs.json").write_bytes(placeholder_artifact().raw)


class ClaimTests(unittest.TestCase):
    def read(self, content):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "claim.json"
            path.write_text(content)
            return verifier.read_claim(path)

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
        path = Path(__file__).parent / "Reference.lean.in"
        template = path.read_text()
        self.assertIn("import Challenge", template)
        self.assertIn("import Artifact", template)
        self.assertIn("theorem certificate : Certificate program exponent", template)
        specialized = verifier.specialize_reference(template, {"numerator": 29, "denominator": 100})
        self.assertEqual(specialized, template.replace(
            ":= 2 -- yukon:exponent-numerator", ":= 29 -- yukon:exponent-numerator"
        ).replace(
            ":= 1 -- yukon:exponent-denominator", ":= 100 -- yukon:exponent-denominator"
        ))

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
            (source / "Alias.lean").symlink_to(source / "Main.lean")
            with self.assertRaises(ValueError):
                verifier.source_files(source, require_main=True)

    def test_all_three_deliverables_are_required(self):
        for missing in ("Main.lean", "claim.json", "programs.json"):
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
        config = json.loads((Path(__file__).parent.parent / "comparator.json").read_text())
        self.assertEqual(config["definition_names"], ["HermiteSVP.Challenge.program"])
        self.assertEqual(set(config["theorem_names"]), {
            "HermiteSVP.Challenge.certificate", "HermiteSVP.Challenge.program_matches_artifact",
        })
        self.assertEqual(set(config["permitted_axioms"]), {"propext", "Quot.sound", "Classical.choice"})
        self.assertNotIn("sorryAx", config["permitted_axioms"])
        self.assertEqual(config["challenge_module"], "Reference")
        self.assertEqual(config["solution_module"], "Main")

    def test_reference_isolated_from_candidate_and_artifact_read_only(self):
        with patch.object(verifier.subprocess, "run") as run:
            run.return_value = subprocess.CompletedProcess([], 0)
            verifier.container(IMAGE, ["lake", "build", "+Reference:olean"],
                               reference="/reference", artifact="/delivered",
                               build="/reference-build", writable_build=True)
        command = run.call_args_list[0].args[0]
        self.assertIn(
            "type=bind,src=/reference,dst=/workspace/.yukon/reference-generated,readonly", command,
        )
        self.assertIn("type=bind,src=/delivered,dst=/workspace/.yukon/generated,readonly", command)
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
                verifier.container(IMAGE, ["lake", "build", "+Main:olean"])
        command = run.call_args_list[0].args[0]
        cleanup = run.call_args_list[1].args[0]
        self.assertEqual(cleanup[:3], ["docker", "rm", "--force"])
        self.assertEqual(cleanup[3], command[command.index("--name") + 1])

    def test_unavailable_runner_removes_stale_score(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / ".yukon").mkdir()
            for name in ("accepted.json", "score.json"):
                (root / ".yukon" / name).write_text('{"score":0}\n')
            with patch.object(verifier, "ROOT", root), patch.object(
                verifier, "prerequisites", side_effect=RuntimeError("unsupported runner")
            ), self.assertRaises(RuntimeError):
                verifier.verify()
            self.assertFalse((root / ".yukon/score.json").exists())
            self.assertFalse((root / ".yukon/accepted.json").exists())


class AcceptanceTests(unittest.TestCase):
    STAGES = ["template", "reference-build", "reference-export", "build", "export", "comparator"]

    def run_fixture(self, failure=None, fingerprint="fixed", scored=False):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / ".yukon").mkdir()
            populate(root / "submission")
            (root / ".yukon/image.json").write_text(json.dumps({"image": IMAGE, "fingerprint": "fixed"}))
            accepted = root / ".yukon/accepted.json"
            score = root / ".yukon/score.json"
            accepted.write_text('{"accepted":true}\n')
            score.write_text('{"score":0}\n')
            claim = {"numerator": 29, "denominator": 100}
            expected = verifier.specialize_reference(TEMPLATE, claim)
            stages = []
            reference_build = shared_artifact = None

            def container(_image, command, **kwargs):
                nonlocal reference_build, shared_artifact
                if command[0] == "cat":
                    stage = "template"
                elif command[0] == "lake":
                    stage = "reference-build" if "+Reference:olean" in command else "build"
                else:
                    stage = "reference-export" if command[-1] == "Reference" else "export"
                stages.append(stage)
                if stage == failure:
                    raise subprocess.CalledProcessError(1, command)
                if stage == "template":
                    return subprocess.CompletedProcess(command, 0, stdout=TEMPLATE.encode())
                artifact_file = kwargs["artifact"] / "Artifact.lean"
                self.assertEqual(artifact_file.read_text(), placeholder_artifact().lean_source())
                self.assertEqual(artifact_file.stat().st_mode & 0o222, 0)
                if shared_artifact is None:
                    shared_artifact = artifact_file
                self.assertEqual(shared_artifact, artifact_file)
                if stage.startswith("reference-"):
                    self.assertNotIn("source", kwargs)
                    self.assertEqual((kwargs["reference"] / "Reference.lean").read_text(), expected)
                    reference_build = kwargs["build"]
                else:
                    self.assertNotIn("reference", kwargs)
                    self.assertNotEqual(kwargs["build"], reference_build)
                    self.assertEqual(verifier.read_claim(kwargs["source"] / "claim.json"), claim)
                if "stdout" in kwargs:
                    kwargs["stdout"].write(b"fixture export")

            def comparator(command, **kwargs):
                self.assertIn("--challenge-from-export", command)
                self.assertIn("--solution-from-export", command)
                self.assertNotIn("--inadvisably-no-sandbox", command)
                stages.append("comparator")
                if failure == "comparator":
                    raise subprocess.CalledProcessError(1, command)

            with patch.object(verifier, "ROOT", root), patch.object(verifier, "prerequisites"), \
                 patch.object(verifier, "fingerprint", return_value=fingerprint), \
                 patch.object(verifier, "container", side_effect=container), \
                 patch.object(verifier.subprocess, "run", side_effect=comparator):
                run = verifier.benchmark if scored else verifier.verify
                if failure or fingerprint != "fixed":
                    with self.assertRaises((RuntimeError, subprocess.CalledProcessError)):
                        run()
                    self.assertFalse(accepted.exists())
                    self.assertFalse(score.exists())
                else:
                    result = run()
                    receipt = json.loads(accepted.read_text())
                    self.assertTrue(receipt["accepted"])
                    self.assertEqual(receipt["bound"], claim)
                    self.assertEqual(receipt["program_sha256"], placeholder_artifact().digest)
                    self.assertEqual(receipt["program_states"], 1)
                    self.assertEqual(len(receipt["artifact_source_sha256"]), 64)
                    if scored:
                        self.assertEqual(result["score"], verifier.bound_score(claim))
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


if __name__ == "__main__":
    unittest.main()
