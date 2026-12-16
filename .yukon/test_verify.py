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
from tracks import get_track


TEMPLATE = ("def n : Nat := 2 -- yukon:dimension\n"
            "def cycleBound : Nat := 1 -- yukon:cycle-bound\n"
            "def spaceBound : Nat := 1 -- yukon:space-bound\n"
            "def gammaNumerator : Nat := 1 -- yukon:gamma-numerator\n"
            "def gammaDenominator : Nat := 1 -- yukon:gamma-denominator\n"
            "theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound "
            "gammaNumerator gammaDenominator := by\n")
IMAGE = "sha256:" + "a" * 64
CLAIM = {"n": 8, "W": 13835494, "S": 41728, "gammaNumerator": 4, "gammaDenominator": 3}
TRACK = get_track("dim-8")


def evaluation(scores=True, validity=True):
    return json.dumps({"policies": {"scoring": {"n": TRACK.dimension}, "validity": {"n": TRACK.dimension}},
                       "fields": {"scores": scores, "validity": validity}})


def populate(source):
    source.mkdir(parents=True)
    (source / "RiscvMain.lean").write_text("-- candidate proof\n")
    (source / "claim.json").write_text(json.dumps(CLAIM))
    (source / "programs.json").write_bytes(placeholder_artifact().raw)


def lake_failure_log(*jobs):
    """Lake 4.36 prints compiler jobs and the final list of failed targets to stdout."""
    lines = []
    for index, (module, source, diagnostic) in enumerate(jobs, 1):
        lines.extend([
            f"✖ [{index}/{len(jobs)}] Building {module} (1.0s)",
            f"trace: .> LEAN_PATH=/workspace/.lake/build/lib/lean /opt/lean/bin/lean /workspace/{source} --json",
            f"error: {diagnostic}",
        ])
    lines.append("Some required targets logged failures:")
    lines.extend(f"- {module}" for module, _, _ in jobs)
    return "\n".join(lines) + "\n"


class ClaimTests(unittest.TestCase):
    def read(self, content):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "claim.json"
            path.write_text(content)
            return verifier.read_claim(path)

    def test_coordinates_are_exact_bounded_integers(self):
        for dimension in (2, 8, 1024):
            for cycles in (1, CLAIM["W"], 2**48, 2**53 + 1, 2**140, 2**140 + 1,
                           2**256 - 1, 2**256):
                claim = {**CLAIM, "n": dimension, "W": cycles}
                self.assertEqual(self.read(json.dumps(claim)), claim)
        for numerator, denominator in ((1, 10**18), (10**18, 1), (10**350, 10**350), (4, 5)):
            claim = {**CLAIM, "gammaNumerator": numerator, "gammaDenominator": denominator}
            self.assertEqual(self.read(json.dumps(claim)), claim)
        invalid_component = (0, -1, True, 1.0, "1", None)
        for name, invalid in (("n", (1, 1025, True, 2.0, "2", None)),
                              ("W", (0, -1, 2**256 + 1, True, 1.0, "1", None)),
                              ("S", (0, -1, verifier.MAX_SPACE_BOUND + 1, True, 1.0, "1", None)),
                              ("gammaNumerator", invalid_component), ("gammaDenominator", invalid_component)):
            for value in invalid:
                with self.subTest(name=name, value=value), self.assertRaises(ValueError):
                    self.read(json.dumps({**CLAIM, name: value}))

    def test_dimension_selects_reference_and_never_enters_pareto_scores(self):
        dim400, dim401 = ({**CLAIM, "n": n} for n in (400, 401))
        self.assertEqual(verifier.pareto_scores(dim400), verifier.pareto_scores(dim401))
        self.assertNotEqual(verifier.specialize_reference(TEMPLATE, dim400),
                            verifier.specialize_reference(TEMPLATE, dim401))

    def test_cycle_bound_rounds_scores_up_without_rounding_the_proof_claim(self):
        for cycles in (1, CLAIM["W"], 2**48 + 1, 2**53, 2**53 + 1, 2**53 + 3,
                       2**120 + 1, 2**140 - 1, 2**140, 2**140 + 1,
                       2**255 + 1, 2**256 - 1, 2**256):
            with self.subTest(cycles=cycles):
                claim = self.read(json.dumps({**CLAIM, "W": cycles}))
                self.assertIn(f"def cycleBound : Nat := {cycles} -- yukon:cycle-bound",
                              verifier.specialize_reference(TEMPLATE, claim))
                scores = json.loads(json.dumps(verifier.pareto_scores(claim)), parse_int=float)
                self.assertGreaterEqual(scores[0], cycles)
                self.assertLess(math.nextafter(scores[0], -math.inf), cycles)

    def test_space_bound_admits_rv64_capacity_and_rounds_scores_up(self):
        maximum = 8 * 2**64 + 33 * 64 + 7
        for bits in (CLAIM["S"], 2**39 + 4096, 2**53, 2**53 + 1, 2**53 + 3, maximum):
            with self.subTest(bits=bits):
                claim = self.read(json.dumps({**CLAIM, "S": bits}))
                self.assertIn(f"def spaceBound : Nat := {bits} -- yukon:space-bound",
                              verifier.specialize_reference(TEMPLATE, claim))
                scores = json.loads(json.dumps(verifier.pareto_scores(claim)), parse_int=float)
                self.assertGreaterEqual(scores[1], bits)
                self.assertLess(math.nextafter(scores[1], -math.inf), bits)
        with self.assertRaisesRegex(ValueError, "S must be an integer"):
            self.read(json.dumps({**CLAIM, "S": maximum + 1}))

    def test_multiplier_remains_positive_and_finite_in_score_json(self):
        tiny = {**CLAIM, "gammaNumerator": 1, "gammaDenominator": 10**400}
        self.assertEqual(verifier.pareto_scores(self.read(json.dumps(tiny)))[2],
                         math.nextafter(0.0, math.inf))
        for numerator in (10**400, int(float.fromhex("0x1.fffffffffffffp1023")) + 1):
            with self.assertRaisesRegex(ValueError, "finite Pareto score"):
                self.read(json.dumps({**CLAIM, "gammaNumerator": numerator, "gammaDenominator": 1}))

    def test_rejects_ambiguous_or_invalid_claims(self):
        for text in (json.dumps({**CLAIM, "score": 0}), json.dumps(CLAIM)[:-1] + ', "gammaNumerator": 2}',
                     json.dumps({**CLAIM, "W": math.nan}), json.dumps({**CLAIM, "W": math.inf}),
                     '{"n":2,"W":1}', '[]', '{}', ' ' * 4097):
            with self.subTest(content=text[:60]), self.assertRaises(ValueError):
                self.read(text)
        for field in CLAIM:
            with self.subTest(missing=field), self.assertRaises(ValueError):
                self.read(json.dumps({name: value for name, value in CLAIM.items() if name != field}))

    def test_trusted_reference_binds_dimension_and_all_scores(self):
        template = "def other : Nat := 1\n" + (verifier.ROOT / verifier.TEMPLATE).read_text()
        claim = {**CLAIM, "gammaNumerator": 10**18 - 1, "gammaDenominator": 10**18}
        reference = verifier.specialize_reference(template, claim)
        self.assertIn("def other : Nat := 1\n", reference)
        for name, key, marker in (("n", "n", "dimension"),
                                  ("cycleBound", "W", "cycle-bound"),
                                  ("spaceBound", "S", "space-bound"),
                                  ("gammaNumerator", "gammaNumerator", "gamma-numerator"),
                                  ("gammaDenominator", "gammaDenominator", "gamma-denominator")):
            self.assertIn(f"def {name} : Nat := {claim[key]} -- yukon:{marker}\n", reference)
            line = next(line for line in template.splitlines() if line.endswith(f"-- yukon:{marker}"))
            for invalid in (template + line, template.replace(line, "")):
                with self.subTest(marker=marker), self.assertRaises(ValueError):
                    verifier.specialize_reference(invalid, claim)

    def test_reference_template_uses_the_protected_contract(self):
        template = (verifier.ROOT / verifier.TEMPLATE).read_text()
        self.assertIn("import Challenge", template)
        self.assertIn("import RiscvArtifact", template)
        reference = verifier.specialize_reference(template, {**CLAIM, "n": 1024, "W": 987})
        self.assertIn("RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator", reference)
        self.assertIn("def n : Nat := 1024 -- yukon:dimension", reference)
        self.assertIn("def cycleBound : Nat := 987 -- yukon:cycle-bound", reference)
        self.assertIn("def gammaNumerator : Nat := 4 -- yukon:gamma-numerator", reference)
        self.assertIn("def gammaDenominator : Nat := 3 -- yukon:gamma-denominator", reference)

    def test_multiplier_score_rounds_up_to_the_closest_eligible_float(self):
        for a, b in ((1, 1), (4, 8), (1, 3), (4, 5), (10**18, 1), (1, 10**18), (2**53 + 1, 2**53)):
            with self.subTest(numerator=a, denominator=b):
                claim = {**CLAIM, "gammaNumerator": a, "gammaDenominator": b}
                cycles, space, upper = verifier.pareto_scores(claim)
                self.assertEqual([cycles, space], [CLAIM["W"], CLAIM["S"]])
                exact = Fraction(a, b)
                self.assertGreaterEqual(Fraction.from_float(upper), exact)
                self.assertLess(Fraction.from_float(math.nextafter(upper, -math.inf)), exact)


class SurfaceTests(unittest.TestCase):
    def test_check_submission_reads_only_selected_dimension(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            populate(root / TRACK.source)
            sibling = get_track("dim-9")
            populate(root / sibling.source)
            with patch.object(verifier, "ROOT", root):
                self.assertEqual(verifier.check_submission(TRACK)["claim"], CLAIM)
                with self.assertRaisesRegex(verifier.InvalidSubmission, "dim-9 requires n = 9"):
                    verifier.check_submission(sibling)
            for name in ("dim-08", "dim-1", "dim-1025", "../dim-8", "dim-8/../dim-9"):
                with self.subTest(name=name), self.assertRaises(ValueError):
                    get_track(name)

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

    def test_candidate_snapshot_mounted_at_lakes_shared_module_path(self):
        with patch.object(verifier.subprocess, "run") as run:
            verifier.container(IMAGE, ["lake", "build", "+RiscvMain:olean"], source="/candidate")
        command = run.call_args_list[0].args[0]
        self.assertIn("type=bind,src=/candidate,dst=/workspace/submission/dim-2,readonly", command)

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

    def test_unavailable_runner_removes_only_the_selected_tracks_stale_results(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sibling = get_track("dim-9")
            populate(root / TRACK.source)
            for track in (TRACK, sibling):
                (root / track.state).mkdir(parents=True)
                for path in (root / track.receipt, root / track.score):
                    path.write_text('{"scores":[2,1]}\n')
            with patch.object(verifier, "ROOT", root), patch.object(
                verifier, "prerequisites", side_effect=RuntimeError("unsupported runner")
            ), self.assertRaises(RuntimeError):
                verifier.benchmark(TRACK)
            self.assertFalse((root / TRACK.score).exists())
            self.assertFalse((root / TRACK.receipt).exists())
            self.assertTrue((root / sibling.score).is_file())
            self.assertTrue((root / sibling.receipt).is_file())

    def test_no_candidate_files_enter_setup_context(self):
        files = verifier.fixed_files()
        self.assertFalse(any(path.is_relative_to(verifier.ROOT / "submission") for path in files))
        self.assertIn(verifier.ROOT / verifier.TEMPLATE, files)
        self.assertIn(verifier.ROOT / "theorem/Challenge.lean", files)
        self.assertTrue(all(path.is_file() for path in files))


class AcceptanceTests(unittest.TestCase):
    STAGES = ["template", "reference-build", "reference-export", "build", "export", "comparator"]

    def run_fixture(self, failure=None, fingerprint="fixed", scores=True, validity=True,
                    missing=False, comparator_error="", invalid_input=False, wrong_dimension=False,
                    expected_space_score=CLAIM["S"], expected_cycle_score=CLAIM["W"],
                    build_log=None, build_status=1, rejected_at=None):
        with tempfile.TemporaryDirectory() as temporary, open(os.devnull, "w") as job_output:
            root = Path(temporary)
            state = root / ".yukon"
            state.mkdir()
            if not missing:
                source = root / TRACK.source
                populate(source)
                if build_log is not None:
                    (source / "Submission").mkdir()
                    (source / "Submission/Helper.lean").write_text("-- candidate helper\n")
                if invalid_input:
                    (source / "claim.json").write_text('{"W": 1}')
                if wrong_dimension:
                    (source / "claim.json").write_text(json.dumps({**CLAIM, "n": 9}))
            (state / "image.json").write_text(json.dumps({
                "image": IMAGE, "image_source": "built", "fingerprint": "fixed",
            }))
            (root / TRACK.state).mkdir()
            accepted = root / TRACK.receipt
            score = root / TRACK.score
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
                if stage == "build" and build_log is not None:
                    kwargs["stdout"].write(build_log.encode())
                    if build_status is None:
                        raise subprocess.TimeoutExpired(command, verifier.TIMEOUT)
                    raise subprocess.CalledProcessError(build_status, command)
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
                if stage in ("reference-export", "export"):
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
                 patch("sys.stdout", job_output), \
                 patch.dict(os.environ, {"YUKON_EVALUATION": evaluation(scores, validity)}):
                if failure or fingerprint != "fixed" or (build_log is not None and rejected_at is None):
                    expected_error = (subprocess.TimeoutExpired if build_status is None
                                      else (RuntimeError, subprocess.CalledProcessError))
                    with self.assertRaises(expected_error):
                        verifier.benchmark(TRACK)
                    self.assertFalse(accepted.exists())
                    self.assertFalse(score.exists())
                elif missing or invalid_input or wrong_dimension or comparator_error or rejected_at:
                    if validity:
                        result = verifier.benchmark(TRACK)
                        self.assertIs(result["valid"], False)
                        reason = result["reason"]
                        self.assertTrue(reason)
                        self.assertEqual("scores" in result, scores)
                        if scores:
                            self.assertIsNone(result["scores"])
                        self.assertNotIn("metrics", result)
                        self.assertEqual(json.loads(score.read_text()), result)
                    else:
                        with self.assertRaises(verifier.InvalidSubmission) as caught:
                            verifier.benchmark(TRACK)
                        reason = str(caught.exception)
                        self.assertFalse(score.exists())
                    if rejected_at:
                        self.assertIn(rejected_at, reason)
                        self.assertLessEqual(len(reason), 4000)
                    self.assertFalse(accepted.exists())
                else:
                    result = verifier.benchmark(TRACK)
                    receipt = json.loads(accepted.read_text())
                    self.assertIs(receipt["accepted"], True)
                    self.assertEqual(receipt["claim"], CLAIM)
                    self.assertEqual(receipt["routing"], {"n": CLAIM["n"]})
                    wire_receipt = json.loads(accepted.read_text(), parse_int=float)
                    self.assertEqual(wire_receipt["cyclesExact"], str(CLAIM["W"]))
                    self.assertEqual(receipt["spaceBitsExact"], str(CLAIM["S"]))
                    self.assertEqual(receipt["gamma"], {"numerator": "4", "denominator": "3"})
                    self.assertEqual(receipt["program_sha256"], placeholder_artifact().digest)
                    self.assertEqual(receipt["program_bytes"], 4)
                    self.assertEqual(len(receipt["artifact_source_sha256"]), 64)
                    self.assertEqual("scores" in result, scores)
                    self.assertEqual("valid" in result, validity)
                    if scores:
                        self.assertEqual(result["scores"], [
                            expected_cycle_score, expected_space_score, math.nextafter(4 / 3, math.inf),
                        ])
                    if validity:
                        self.assertIs(result["valid"], True)
                    self.assertEqual(result["metrics"]["n"], CLAIM["n"])
                    self.assertEqual(result["metrics"]["W"], CLAIM["W"])
                    self.assertEqual(result["metrics"]["S"], CLAIM["S"])
                    wire_metrics = json.loads(score.read_text(), parse_int=float)["metrics"]
                    self.assertEqual(wire_metrics["cyclesExact"], str(CLAIM["W"]))
                    self.assertEqual(wire_metrics["spaceBitsExact"], str(CLAIM["S"]))
                    self.assertEqual(result["metrics"]["gammaNumerator"], str(CLAIM["gammaNumerator"]))
                    self.assertEqual(result["metrics"]["gammaDenominator"], str(CLAIM["gammaDenominator"]))
                    self.assertEqual(result["metrics"]["programBytes"], receipt["program_bytes"])
                    self.assertEqual(result["metrics"]["program_sha256"], receipt["program_sha256"])
                    self.assertEqual(json.loads(score.read_text()), result)
            return stages

    def test_every_evaluation_mode_rechecks_and_reports_requested_fields(self):
        for scores, validity in ((True, True), (True, False), (False, True)):
            with self.subTest(scores=scores, validity=validity):
                self.assertEqual(self.run_fixture(scores=scores, validity=validity), self.STAGES)

    def test_receipts_distinguish_pull_and_rebuild_with_the_same_pin(self):
        built_id = "sha256:" + "b" * 64
        with tempfile.TemporaryDirectory() as tmp, patch.object(verifier, "ROOT", Path(tmp)), \
             patch.object(verifier, "prerequisites"), patch.object(verifier, "install_judge"), \
             patch.object(verifier, "build_image", return_value=built_id) as build, \
             patch.object(verifier, "container") as container, \
             patch.object(subprocess, "run"), patch.object(subprocess, "check_output") as inspect, \
             patch.dict(os.environ, {"YUKON_EVALUATION": ""}):
            root = Path(tmp)
            populate(root / TRACK.source)
            template = root / verifier.TEMPLATE
            template.parent.mkdir()
            template.write_text(TEMPLATE)
            container.return_value.stdout = template.read_bytes()
            with patch.object(verifier, "fixed_files", side_effect=lambda: [template]):
                inputs = verifier.fingerprint(include_pin=False)
                (root / verifier.IMAGE_PIN).write_text(json.dumps({
                    "inputs": inputs, "digest": "sha256:" + "d" * 64,
                }))
                inspect.return_value = json.dumps([{
                    "Id": IMAGE, "Os": "linux", "Architecture": "amd64",
                    "Config": {"Labels": {verifier.INPUT_LABEL: inputs}},
                }])
                trusted = verifier.fingerprint()
                for rebuild, image, source in [(False, IMAGE, "pulled"), (True, built_id, "built")]:
                    container.reset_mock()
                    verifier.setup(rebuild=rebuild)
                    metrics = verifier.benchmark(TRACK)["metrics"]
                    receipt = json.loads((root / TRACK.receipt).read_text())
                    self.assertEqual({c.args[0] for c in container.call_args_list}, {image})
                    for record in (receipt, metrics):
                        self.assertEqual(record["trusted_sha256"], trusted)
                        self.assertEqual(record["docker_image_id"], image)
                        self.assertEqual(record["docker_image_source"], source)
                build.assert_called_once_with(inputs)
                inspect.assert_called_once()

    def test_exact_space_metadata_survives_binary64_json_parsers(self):
        with patch.dict(CLAIM, S=2**60 + 1):
            self.assertEqual(self.run_fixture(expected_space_score=2**60 + 256), self.STAGES)

    def test_exact_cycle_metadata_survives_binary64_json_parsers(self):
        for cycles, expected_score in ((2**120 + 1, 2**120 + 2**68),
                                       (2**140 + 1, 2**140 + 2**88),
                                       (2**255 + 1, 2**255 + 2**203),
                                       (2**256 - 1, 2**256), (2**256, 2**256)):
            for scores, validity in ((True, True), (True, False), (False, True)):
                with self.subTest(cycles=cycles, scores=scores, validity=validity), \
                     patch.dict(CLAIM, W=cycles):
                    self.assertEqual(self.run_fixture(expected_cycle_score=expected_score,
                                                      scores=scores, validity=validity), self.STAGES)

    def test_every_failed_stage_removes_stale_acceptance_and_score(self):
        for stage in self.STAGES:
            with self.subTest(stage=stage):
                self.run_fixture(failure=stage)

    def test_candidate_compiler_errors_report_the_selected_track_and_requested_fields(self):
        for module, filename, message in (
            ("RiscvMain", "RiscvMain.lean", "Type mismatch\n  True\nhas type\n  Prop\nbut is expected to have type\n  Nat"),
            ("Submission.Helper", "Submission/Helper.lean", "Unknown identifier `missingProof`"),
        ):
            source = f"submission/dim-2/{filename}"
            log = lake_failure_log((module, source, f"{source}:1:0: {message}"))
            reason = f"{TRACK.source}/{filename}:1:0: {message.splitlines()[0]}"
            for scores, validity in ((True, True), (False, True), (True, False)):
                with self.subTest(module=module, scores=scores, validity=validity):
                    stages = self.run_fixture(build_log=log, rejected_at=reason, scores=scores, validity=validity)
                    self.assertEqual(stages, self.STAGES[:4])

    def test_long_and_parallel_candidate_diagnostics_produce_a_bounded_reason(self):
        main = "submission/dim-2/RiscvMain.lean"
        helper = "submission/dim-2/Submission/Helper.lean"
        main_job = ("RiscvMain", main, f"{main}:1:0: Unknown identifier " + "a" * 131072)
        helper_job = ("Submission.Helper", helper, f"{helper}:1:0: Unknown identifier `missingProof`")
        for jobs in ((main_job,), (helper_job, main_job)):
            with self.subTest(targets=[module for module, _, _ in jobs]):
                stages = self.run_fixture(build_log=lake_failure_log(*jobs), rejected_at=TRACK.source + "/")
                self.assertEqual(stages, self.STAGES[:4])

    def test_unattributable_build_failures_remain_runner_errors(self):
        source = "submission/dim-2/RiscvMain.lean"
        candidate = ("RiscvMain", source, f"{source}:1:0: Unknown identifier `missingProof`")
        trusted = ".yukon/generated/RiscvArtifact.lean"
        artifact = ("RiscvArtifact", trusted, f"{trusted}:2:4: Type mismatch")
        absent = "submission/dim-2/Submission/Absent.lean"
        disk_error = f"{source}:1:0: failed to create output file: No space left on device"
        unknown_error = f"{source}:1:0: unrecognized compiler condition"
        for description, log, status in (
            ("unlocated", lake_failure_log(("RiscvMain", source, "failed to create output")), 1),
            ("positioned I/O error", lake_failure_log(("RiscvMain", source, disk_error)), 1),
            ("unknown positioned error", lake_failure_log(("RiscvMain", source, unknown_error)), 1),
            ("summary only", "Some required targets logged failures:\n- RiscvMain\n", 1),
            ("trusted source", lake_failure_log(artifact), 1),
            ("parallel mixed failures", lake_failure_log(candidate, artifact), 1),
            ("missing snapshot source", lake_failure_log(("Submission.Absent", absent,
                                                          f"{absent}:1:0: Unknown identifier `x`")), 1),
            ("compiler signal", lake_failure_log(("RiscvMain", source,
                                                  f"{candidate[2]}\nerror: Lean exited with code 139")), 1),
            ("Docker failure", lake_failure_log(candidate), 125),
            ("client signal", lake_failure_log(candidate), -9),
            ("wall timeout", lake_failure_log(candidate), None),
        ):
            with self.subTest(description=description):
                self.assertEqual(self.run_fixture(build_log=log, build_status=status), self.STAGES[:4])

    def test_changed_trusted_inputs_fail_before_build(self):
        self.assertEqual(self.run_fixture(fingerprint="changed"), [])

    def test_candidate_errors_produce_invalidity_and_cannot_earn_score(self):
        for scores, validity in ((True, True), (True, False), (False, True)):
            for problem, stages in (({"missing": True}, []), ({"invalid_input": True}, []),
                                    ({"wrong_dimension": True}, []),
                                    ({"comparator_error": "error: Illegal axiom detected: test"}, self.STAGES),
                                    ({"comparator_error": "error: Const does not match between challenge and target "
                                                          "HermiteSVP.RiscvChallenge.gammaNumerator"}, self.STAGES),
                                    ({"comparator_error": "error: Const does not match between challenge and target "
                                                          "HermiteSVP.RiscvChallenge.n"}, self.STAGES)):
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
                verifier.evaluation_fields(TRACK)

    def test_each_policy_must_select_the_exact_integer_dimension(self):
        for field in ("scoring", "validity"):
            for policy in (None, {}, {"dimension": 8}, {"n": 8, "extra": 0},
                           {"n": 7}, {"n": 8.0}, {"n": True}, {"n": "8"}):
                request = json.loads(evaluation())
                request["policies"][field] = policy
                with self.subTest(field=field, policy=policy), patch.dict(os.environ, {
                    "YUKON_EVALUATION": json.dumps(request),
                }), self.assertRaisesRegex(ValueError, TRACK.name):
                    verifier.evaluation_fields(TRACK)


if __name__ == "__main__":
    unittest.main()
