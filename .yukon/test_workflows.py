"""Exercise the actual inline PR gate and the score-artifact routing contract."""

import ast
import json
from pathlib import Path
import textwrap
import unittest

ROOT = Path(__file__).parent.parent


class WorkflowTests(unittest.TestCase):
    def gate(self):
        source = (ROOT / ".github/workflows/test-pr.yml").read_text()
        script = source.split("python3 - <<'PY'\n", 1)[1].rsplit("          PY", 1)[0]
        tree = ast.parse(textwrap.dedent(script))
        function = next(node for node in tree.body
                        if isinstance(node, ast.FunctionDef) and node.name == "needs_benchmark")
        namespace = {}
        exec(compile(ast.Module(body=[function], type_ignores=[]), "<actual PR gate>", "exec"),
             namespace)
        return namespace["needs_benchmark"]

    def test_only_same_repository_submission_only_pr_is_delegated(self):
        gate = self.gate()
        self.assertFalse(gate("pull_request", True, "submissions/123",
                              [b"submission/Main.lean", b"submission/programs.json"]))
        cases = [
            ("workflow_dispatch", True, "submissions/123", [b"submission/Main.lean"]),
            ("pull_request", False, "submissions/123", [b"submission/Main.lean"]),
            ("pull_request", True, "feature", [b"submission/Main.lean"]),
            ("pull_request", True, "submissions/123", [b"HermiteSVP.lean"]),
            ("pull_request", True, "submissions/123", [b"submission/Main.lean", b".yukon/verify.py"]),
            ("pull_request", True, "submissions/123", [b"submission/Main.lean", b"theorem/Main.lean"]),
            ("pull_request", True, "submissions/123", []),
        ]
        for case in cases:
            with self.subTest(case=case):
                self.assertTrue(gate(*case))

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
        import verify
        self.assertTrue(all(path in verify.fixed_files() for path in (ROOT / "tests").rglob("*.lean")))


if __name__ == "__main__":
    unittest.main()
