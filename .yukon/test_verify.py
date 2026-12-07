"""Offline harness regressions; mocked processes do not replace kernel verification."""

from fractions import Fraction
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import verify as verifier
from artifact import placeholder_artifact


TEMPLATE = ("def maxDimension : Nat := 2 -- yukon:max-dimension\n"
            "def cycleBound : Nat := 1 -- yukon:cycle-bound\n"
            "def deltaNumerator : Nat := 1 -- yukon:delta-numerator\n"
            "def deltaDenominator : Nat := 1 -- yukon:delta-denominator\n"
            "theorem certificate : RiscvPrefixCertificate maxDimension image cycleBound "
            "deltaNumerator deltaDenominator := by\n")
IMAGE = "sha256:" + "a" * 64
CLAIM = {"maxDimension": 8, "cycles": 13835494, "deltaNumerator": 4, "deltaDenominator": 3}


def evaluation(scores=True, validity=True):
    return json.dumps({"policies": {"scoring": None, "validity": None},
                       "fields": {"scores": scores, "validity": validity}})


def populate(source):
    source.mkdir(parents=True)
    (source / "RiscvMain.lean").write_text("-- candidate proof\n")
    (source / "claim.json").write_text(json.dumps(CLAIM))
    (source / "programs.json").write_bytes(placeholder_artifact().raw)


class ClaimTests(unittest.TestCase):
    def read(self, content):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "claim.json"
            path.write_text(content)
            return verifier.read_claim(path)

    def test_coordinates_are_exact_bounded_integers(self):
        for dimension in (2, 8, 1024):
            for cycles in (1, CLAIM["cycles"], 2**48):
                claim = {**CLAIM, "maxDimension": dimension, "cycles": cycles}
                self.assertEqual(self.read(json.dumps(claim)), claim)
                self.assertEqual(int(float(cycles)), cycles)
        for numerator, denominator in ((1, 10**18), (10**18, 1), (10**18, 10**18), (4, 5)):
            claim = {**CLAIM, "deltaNumerator": numerator, "deltaDenominator": denominator}
            self.assertEqual(self.read(json.dumps(claim)), claim)
        invalid_component = (0, -1, 10**18 + 1, True, 1.0, "1", None)
        for name, invalid in (("maxDimension", (1, 1025, True, 2.0, "2", None)),
                              ("cycles", (0, -1, 2**48 + 1, True, 1.0, "1", None)),
                              ("deltaNumerator", invalid_component), ("deltaDenominator", invalid_component)):
            for value in invalid:
                with self.subTest(name=name, value=value), self.assertRaises(ValueError):
                    self.read(json.dumps({**CLAIM, name: value}))

    def test_rejects_ambiguous_or_invalid_claims(self):
        for text in (json.dumps({**CLAIM, "score": 0}), json.dumps(CLAIM)[:-1] + ', "deltaNumerator": 2}',
                     json.dumps({**CLAIM, "cycles": math.nan}), json.dumps({**CLAIM, "cycles": math.inf}),
                     '{"maxDimension":2,"cycles":1}', '[]', '{}', ' ' * 4097):
            with self.subTest(content=text[:60]), self.assertRaises(ValueError):
                self.read(text)
        for field in CLAIM:
            with self.subTest(missing=field), self.assertRaises(ValueError):
                self.read(json.dumps({name: value for name, value in CLAIM.items() if name != field}))

    def test_trusted_reference_binds_dimension_and_cycles(self):
        template = "def other : Nat := 1\n" + TEMPLATE
        claim = {**CLAIM, "deltaNumerator": 10**18 - 1, "deltaDenominator": 10**18}
        reference = verifier.specialize_reference(template, claim)
        self.assertIn("def other : Nat := 1\n", reference)
        for name, key, marker in (("maxDimension", "maxDimension", "max-dimension"),
                                  ("cycleBound", "cycles", "cycle-bound"),
                                  ("deltaNumerator", "deltaNumerator", "delta-numerator"),
                                  ("deltaDenominator", "deltaDenominator", "delta-denominator")):
            self.assertIn(f"def {name} : Nat := {claim[key]} -- yukon:{marker}\n", reference)
            line = next(line for line in template.splitlines() if line.endswith(f"-- yukon:{marker}"))
            for invalid in (template + line, template.replace(line, "")):
                with self.subTest(marker=marker), self.assertRaises(ValueError):
                    verifier.specialize_reference(invalid, claim)

    def test_reference_template_uses_the_protected_contract(self):
        template = (verifier.ROOT / verifier.TEMPLATE).read_text()
        self.assertIn("import Challenge", template)
        self.assertIn("import RiscvArtifact", template)
        reference = verifier.specialize_reference(template, {**CLAIM, "maxDimension": 1024, "cycles": 987})
        self.assertIn("RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator", reference)
        self.assertIn("def maxDimension : Nat := 1024 -- yukon:max-dimension", reference)
        self.assertIn("def cycleBound : Nat := 987 -- yukon:cycle-bound", reference)
        self.assertIn("def deltaNumerator : Nat := 4 -- yukon:delta-numerator", reference)
        self.assertIn("def deltaDenominator : Nat := 3 -- yukon:delta-denominator", reference)

    def test_multiplier_score_rounds_up_to_the_closest_eligible_float(self):
        for a, b in ((1, 1), (4, 8), (1, 3), (4, 5), (10**18, 1), (1, 10**18), (2**53 + 1, 2**53)):
            with self.subTest(numerator=a, denominator=b):
                claim = {**CLAIM, "deltaNumerator": a, "deltaDenominator": b}
                dimension, cycles, upper = verifier.pareto_scores(claim)
                self.assertEqual([dimension, cycles], [CLAIM["maxDimension"], CLAIM["cycles"]])
                exact = Fraction(a, b)
                self.assertGreaterEqual(Fraction.from_float(upper), exact)
                self.assertLess(Fraction.from_float(math.nextafter(upper, -math.inf)), exact)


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
        config = json.loads((verifier.ROOT / verifier.COMPARATOR).read_text())
        self.assertEqual(config["definition_names"], ["HermiteSVP.RiscvChallenge.image"])
        self.assertEqual(set(config["theorem_names"]), {
            "HermiteSVP.RiscvChallenge.certificate", "HermiteSVP.RiscvChallenge.image_matches_artifact",
        })
        self.assertEqual(set(config["permitted_axioms"]), {"propext", "Quot.sound", "Classical.choice"})
        self.assertEqual(config["challenge_module"], "RiscvReference")
        self.assertEqual(config["solution_module"], "RiscvMain")

    def test_reference_isolated_from_candidate_and_artifact_read_only(self):
        with patch.object(verifier.subprocess, "run") as run:
            run.return_value = subprocess.CompletedProcess([], 0)
            verifier.container(IMAGE, ["lake", "build", "+RiscvReference:olean"],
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
                verifier.container(IMAGE, ["lake", "build", "+RiscvMain:olean"])
        command = run.call_args_list[0].args[0]
        cleanup = run.call_args_list[1].args[0]
        self.assertEqual(cleanup[:3], ["docker", "rm", "--force"])
        self.assertEqual(cleanup[3], command[command.index("--name") + 1])

    def test_unavailable_runner_removes_stale_score(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            state = root / ".yukon"
            state.mkdir()
            for path in (state / "accepted.json", state / "score.json"):
                path.write_text('{"scores":[2,1]}\n')
            with patch.object(verifier, "ROOT", root), patch.object(
                verifier, "prerequisites", side_effect=RuntimeError("unsupported runner")
            ), self.assertRaises(RuntimeError):
                verifier.benchmark()
            self.assertFalse((state / "score.json").exists())
            self.assertFalse((state / "accepted.json").exists())

    def test_no_candidate_files_enter_setup_context(self):
        files = verifier.fixed_files()
        self.assertFalse(any(path.is_relative_to(verifier.ROOT / "submission") for path in files))
        self.assertIn(verifier.ROOT / verifier.TEMPLATE, files)
        self.assertIn(verifier.ROOT / "theorem/Challenge.lean", files)
        self.assertTrue(all(path.is_file() for path in files))


class AcceptanceTests(unittest.TestCase):
    STAGES = ["template", "reference-build", "reference-export", "build", "export", "comparator"]

    def run_fixture(self, failure=None, fingerprint="fixed", scores=True, validity=True,
                    missing=False, comparator_error="", invalid_input=False):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            state = root / ".yukon"
            state.mkdir()
            if not missing:
                populate(root / "submission")
                if invalid_input:
                    (root / "submission/claim.json").write_text('{"cycles": 1}')
            (state / "image.json").write_text(json.dumps({"image": IMAGE, "fingerprint": "fixed"}))
            accepted = state / "accepted.json"
            score = state / "score.json"
            accepted.write_text('{"accepted":true}\n')
            score.write_text('{"valid":true,"scores":[1024,1]}\n')
            expected = verifier.specialize_reference(TEMPLATE, CLAIM)
            stages = []
            reference_build = shared_artifact = None

            def container(_image, command, **kwargs):
                nonlocal reference_build, shared_artifact
                self.assertEqual(_image, IMAGE)
                if command[0] == "cat":
                    stage = "template"
                elif command[0] == "lake":
                    stage = "reference-build" if "+RiscvReference:olean" in command else "build"
                else:
                    stage = "reference-export" if command[-1] == "RiscvReference" else "export"
                    self.assertEqual(command, ["python3", "/opt/export.py", command[-1]])
                stages.append(stage)
                if stage == failure:
                    raise subprocess.CalledProcessError(1, command)
                if stage == "template":
                    self.assertEqual(command, ["cat", "/opt/RiscvReference.lean.in"])
                    return subprocess.CompletedProcess(command, 0, stdout=TEMPLATE.encode())
                artifact_file = kwargs["artifact"] / "RiscvArtifact.lean"
                self.assertEqual(artifact_file.read_text(), placeholder_artifact().lean_source())
                self.assertEqual(artifact_file.stat().st_mode & 0o222, 0)
                if shared_artifact is None:
                    shared_artifact = artifact_file
                self.assertEqual(shared_artifact, artifact_file)
                if stage.startswith("reference-"):
                    self.assertNotIn("source", kwargs)
                    self.assertEqual((kwargs["reference"] / "RiscvReference.lean").read_text(), expected)
                    reference_build = kwargs["build"]
                else:
                    self.assertNotIn("reference", kwargs)
                    self.assertNotEqual(kwargs["build"], reference_build)
                    self.assertEqual(verifier.read_claim(kwargs["source"] / "claim.json"), CLAIM)
                if "stdout" in kwargs:
                    kwargs["stdout"].write(b"fixture export")

            def comparator(command, **kwargs):
                self.assertIn("--challenge-from-export", command)
                self.assertIn("--solution-from-export", command)
                self.assertNotIn("--inadvisably-no-sandbox", command)
                self.assertNotIn("YUKON_EVALUATION", kwargs["env"])
                self.assertEqual(command[command.index("--config") + 1], str(root / verifier.COMPARATOR))
                stages.append("comparator")
                if failure == "comparator" or comparator_error:
                    raise subprocess.CalledProcessError(1, command, stderr=comparator_error)

            with patch.object(verifier, "ROOT", root), patch.object(verifier, "prerequisites"), \
                 patch.object(verifier, "fingerprint", return_value=fingerprint), \
                 patch.object(verifier, "container", side_effect=container), \
                 patch.object(verifier.subprocess, "run", side_effect=comparator), \
                 patch.dict(os.environ, {"YUKON_EVALUATION": evaluation(scores, validity)}):
                if failure or fingerprint != "fixed":
                    with self.assertRaises((RuntimeError, subprocess.CalledProcessError)):
                        verifier.benchmark()
                    self.assertFalse(accepted.exists())
                    self.assertFalse(score.exists())
                elif missing or invalid_input or comparator_error:
                    if validity:
                        result = verifier.benchmark()
                        self.assertIs(result["valid"], False)
                        self.assertTrue(result["reason"])
                        self.assertEqual("scores" in result, scores)
                        if scores:
                            self.assertIsNone(result["scores"])
                        self.assertEqual(json.loads(score.read_text()), result)
                    else:
                        with self.assertRaises(verifier.InvalidSubmission):
                            verifier.benchmark()
                        self.assertFalse(score.exists())
                    self.assertFalse(accepted.exists())
                else:
                    result = verifier.benchmark()
                    receipt = json.loads(accepted.read_text())
                    self.assertIs(receipt["accepted"], True)
                    self.assertEqual(receipt["claim"], CLAIM)
                    self.assertEqual(receipt["program_sha256"], placeholder_artifact().digest)
                    self.assertEqual(receipt["program_bytes"], 4)
                    self.assertEqual(len(receipt["artifact_source_sha256"]), 64)
                    self.assertEqual("scores" in result, scores)
                    self.assertEqual("valid" in result, validity)
                    if scores:
                        self.assertEqual(result["scores"], [
                            CLAIM["maxDimension"], CLAIM["cycles"], math.nextafter(4 / 3, math.inf),
                        ])
                    if validity:
                        self.assertIs(result["valid"], True)
                    self.assertEqual(result["metrics"]["maxDimension"], CLAIM["maxDimension"])
                    self.assertEqual(result["metrics"]["certifiedCycles"], CLAIM["cycles"])
                    self.assertEqual(result["metrics"]["deltaNumerator"], str(CLAIM["deltaNumerator"]))
                    self.assertEqual(result["metrics"]["deltaDenominator"], str(CLAIM["deltaDenominator"]))
                    self.assertEqual(result["metrics"]["programBytes"], receipt["program_bytes"])
                    self.assertEqual(result["metrics"]["program_sha256"], receipt["program_sha256"])
                    self.assertEqual(json.loads(score.read_text()), result)
            return stages

    def test_every_evaluation_mode_rechecks_and_reports_requested_fields(self):
        for scores, validity in ((True, True), (True, False), (False, True)):
            with self.subTest(scores=scores, validity=validity):
                self.assertEqual(self.run_fixture(scores=scores, validity=validity), self.STAGES)

    def test_every_failed_stage_removes_stale_acceptance_and_score(self):
        for stage in self.STAGES:
            with self.subTest(stage=stage):
                self.run_fixture(failure=stage)

    def test_changed_trusted_inputs_fail_before_build(self):
        self.assertEqual(self.run_fixture(fingerprint="changed"), [])

    def test_candidate_errors_produce_invalidity_and_cannot_earn_score(self):
        for scores, validity in ((True, True), (True, False), (False, True)):
            for problem, stages in (({"missing": True}, []), ({"invalid_input": True}, []),
                                    ({"comparator_error": "error: Illegal axiom detected: test"}, self.STAGES),
                                    ({"comparator_error": "error: Const does not match between challenge and target "
                                                          "HermiteSVP.RiscvChallenge.deltaNumerator"}, self.STAGES)):
                with self.subTest(problem=problem, scores=scores, validity=validity):
                    self.assertEqual(self.run_fixture(scores=scores, validity=validity, **problem), stages)

    def test_unknown_policies_admission_and_invalid_fields_fail(self):
        normal = json.loads(evaluation())
        cases = ({"policies": {"scoring": "x", "validity": None}}, {"admission": {}},
                 {"retained_result": None}, {"fields": {}}, {"fields": {"scores": True}},
                 {"fields": {"scores": 1, "validity": True}}, {"fields": {"scores": False, "validity": False}})
        for overrides in cases:
            with self.subTest(overrides=overrides), patch.dict(os.environ, {
                "YUKON_EVALUATION": json.dumps({**normal, **overrides}),
            }), self.assertRaises(ValueError):
                verifier.evaluation_fields()


if __name__ == "__main__":
    unittest.main()
