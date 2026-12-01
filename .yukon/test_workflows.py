"""Exercise the actual inline PR gate and the score-artifact routing contract."""

import ast
import json
import os
from pathlib import Path
import tempfile
import textwrap
import unittest

ROOT = Path(__file__).parent.parent


class WorkflowTests(unittest.TestCase):
    def inline_function(self, name):
        source = (ROOT / ".github/workflows/test-pr.yml").read_text()
        script = source.split("python3 - <<'PY'\n", 1)[1].rsplit("          PY", 1)[0]
        tree = ast.parse(textwrap.dedent(script))
        function = next(node for node in tree.body
                        if isinstance(node, ast.FunctionDef) and node.name == name)
        namespace = {"os": os}
        exec(compile(ast.Module(body=[function], type_ignores=[]), "<actual PR gate>", "exec"),
             namespace)
        return namespace[name]

    def test_only_same_repository_submission_only_pr_is_delegated(self):
        gate = self.inline_function("needs_benchmark")
        self.assertFalse(gate("pull_request", True, "submissions/123",
                              [b"submission/Main.lean", b"submission/programs.json"]))
        cases = [
            ("workflow_dispatch", True, "submissions/123", [b"submission/Main.lean"]),
            ("pull_request", False, "submissions/123", [b"submission/Main.lean"]),
            ("pull_request", True, "feature", [b"submission/Main.lean"]),
            ("pull_request", True, "submissions/123", [b"theorem/Challenge.lean"]),
            ("pull_request", True, "submissions/123", [b"submission/Main.lean", b".yukon/verify.py"]),
            ("pull_request", True, "submissions/123", [b"submission/Main.lean", b"theorem/Main.lean"]),
            ("pull_request", True, "submissions/123", []),
        ]
        for case in cases:
            with self.subTest(case=case):
                self.assertTrue(gate(*case))

    def test_only_absent_submission_can_skip_proof_verification(self):
        only_contract = self.inline_function("only_contract_available")
        with tempfile.TemporaryDirectory() as directory:
            submission = Path(directory) / "submission"
            self.assertTrue(only_contract(submission))
            submission.mkdir()
            self.assertFalse(only_contract(submission), "An empty submission must fail the full verifier.")
            (submission / "claim.json").write_text("{}")
            self.assertFalse(only_contract(submission), "A partial submission must fail the full verifier.")
            (submission / "claim.json").unlink()
            submission.rmdir()
            submission.symlink_to(Path(directory) / "missing")
            self.assertFalse(only_contract(submission), "Broken symlinks must not bypass verification.")
            submission.unlink()
            submission.write_text("not a submission directory")
            self.assertFalse(only_contract(submission))

    def test_path_handling_and_exact_commit_inputs(self):
        source = (ROOT / ".github/workflows/test-pr.yml").read_text()
        self.assertIn('"--no-renames"', source)
        self.assertIn('"--no-ext-diff"', source)
        self.assertIn('"--name-only", "-z"', source)
        self.assertIn('changed.split(b"\\0")', source)
        self.assertIn('re.fullmatch(r"[0-9a-f]{40}"', source)
        self.assertNotIn("pull_request_target", source)
        self.assertNotIn("python3 .yukon/", source)
        self.assertIn("persist-credentials: false", source)
        self.assertIn("fetch-depth: 0", source)
        self.assertIn("uses: ./.github/workflows/benchmark.yml", source)
        self.assertIn("contract_only: ${{ needs.changes.outputs.contract_only == 'true' }}", source)

    def test_production_dispatch_cannot_skip_proof_or_emit_a_fake_score(self):
        source = (ROOT / ".github/workflows/benchmark.yml").read_text()
        dispatch = source.split("  workflow_dispatch:", 1)[1].split("  workflow_call:", 1)[0]
        self.assertEqual(dispatch.strip(), "", "Production dispatch exposes no verification bypass.")
        declaration = source.split("      contract_only:", 1)[1].split("\npermissions:", 1)[0]
        self.assertIn("type: boolean", declaration)
        self.assertIn("default: false", declaration)
        steps = source.split("      - name: ")
        for name in ["Benchmark proof", "Prepare score artifact", "Upload score"]:
            step = next(step for step in steps if step.startswith(name))
            self.assertIn("if: ${{ !inputs.contract_only }}", step)
        for name in ["Setup pinned Lean", "Test program binding"]:
            step = next(step for step in steps if step.startswith(name))
            self.assertNotIn("if:", step, "Contract checks must run even without a submission.")

    def test_production_runner_and_artifact_match_manifest(self):
        manifest = json.loads((ROOT / "benchmark.json").read_text())
        workflow = (ROOT / ".github/workflows" / manifest["runner"]["workflow"]).read_text()
        self.assertEqual(manifest["schemaVersion"], 1)
        self.assertEqual(manifest["editablePaths"], ["submission"])
        self.assertNotIn("tracks", manifest)
        self.assertIn("workflow_dispatch:", workflow)
        self.assertNotIn("pull_request:", workflow)
        self.assertIn("ref: ${{ inputs.ref || github.sha }}", workflow)
        self.assertIn("Setup pinned Lean", workflow)
        self.assertIn("Benchmark proof", workflow)
        self.assertIn("include-hidden-files: true", workflow)
        self.assertIn("if-no-files-found: error", workflow)
        self.assertIn(manifest["runner"]["scoreArtifactName"], workflow)
        self.assertIn("cp " + manifest["scorePath"], workflow)
        self.assertIn(".yukon/artifact/.yukon/", workflow)
        self.assertIn("blacksmith-16vcpu-ubuntu-2404", workflow)

    def test_contract_regressions_are_in_trusted_docker_setup(self):
        dockerfile = (ROOT / ".yukon/Dockerfile").read_text()
        self.assertIn("COPY tests/ tests/", dockerfile)
        self.assertIn("+ContractTests:olean", dockerfile)
        self.assertIn("+Reference:olean", dockerfile)
        self.assertNotIn("COPY submission", dockerfile)
        import verify
        self.assertTrue(all(path in verify.fixed_files() for path in (ROOT / "tests").rglob("*.lean")))
        self.assertTrue(all(path in verify.fixed_files() for path in (ROOT / "theorem").rglob("*.lean")))
        self.assertIn(ROOT / ".yukon/Reference.lean.in", verify.fixed_files())


if __name__ == "__main__":
    unittest.main()
