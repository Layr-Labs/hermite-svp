"""Exercise the actual inline PR gate and the score-artifact routing contract."""

import ast
import json
import os
from pathlib import Path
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
        for root in (b"submission-turing", b"submission-riscv"):
            self.assertFalse(gate("pull_request", True, "submissions/123",
                                  [root + b"/Main.lean", root + b"/programs.json"]))
            self.assertFalse(gate("pull_request", True, "submissions/123", [root]))
        cases = [
            ("workflow_dispatch", True, "submissions/123", [b"submission-turing/TuringMain.lean"]),
            ("pull_request", False, "submissions/123", [b"submission-riscv/RiscvMain.lean"]),
            ("pull_request", True, "feature", [b"submission-turing/TuringMain.lean"]),
            ("pull_request", True, "submissions/123", [b"theorem/Challenge.lean"]),
            ("pull_request", True, "submissions/123", [b"submission-turing/TuringMain.lean", b".yukon/verify.py"]),
            ("pull_request", True, "submissions/123", [b"submission-riscv/RiscvMain.lean", b"theorem/Main.lean"]),
            ("pull_request", True, "submissions/123", [b"submission-riscv/RiscvMain.lean", b"submission-turing/TuringMain.lean"]),
            ("pull_request", True, "submissions/123", [b"submission-turing-extra/Main.lean"]),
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
        for track in ("turing", "riscv"):
            self.assertIn(f"uses: ./.github/workflows/benchmark-{track}.yml", source)
        self.assertNotIn("lexists", source)
        self.assertNotIn("contract_only", source)

    def test_production_dispatch_cannot_skip_proof_or_emit_a_fake_score(self):
        source = (ROOT / ".github/workflows/benchmark.yml").read_text()
        self.assertNotIn("contract_only", source)
        steps = source.split("      - name: ")
        for name in ["Benchmark certified", "Prepare score artifact", "Upload score",
                     "Setup pinned Lean", "Test program binding", "Benchmark submission preflight"]:
            step = next(step for step in steps if step.startswith(name))
            self.assertNotIn("if:", step, "Missing submissions must not skip verification.")
        self.assertLess(source.index("check-submission"), source.index("bash .yukon/setup.sh"))

    def test_production_runner_and_artifact_match_manifest(self):
        manifest = json.loads((ROOT / "benchmark.json").read_text())
        workflow = (ROOT / ".github/workflows/benchmark.yml").read_text()
        self.assertEqual(manifest["schemaVersion"], 2)
        self.assertEqual(set(manifest), {"schemaVersion", "name", "tracks"})
        self.assertEqual([track["name"] for track in manifest["tracks"]], ["turing", "riscv"])
        for track in manifest["tracks"]:
            name = track["name"]
            self.assertEqual(track["editablePaths"], [f"submission-{name}"])
            self.assertEqual(track["scorePath"], f".yukon/{name}/score.json")
            self.assertEqual(track["setupCommand"], ["bash", ".yukon/setup.sh", "--track", name])
            self.assertEqual(track["benchmarkCommand"], ["bash", ".yukon/run.sh", "--track", name])
            self.assertEqual(track["runner"]["scoreArtifactName"], f"hermite-svp-{name}-score")
            wrapper = (ROOT / ".github/workflows" / track["runner"]["workflow"]).read_text()
            self.assertIn("workflow_dispatch:\n", wrapper)
            dispatch = wrapper.split("  workflow_dispatch:", 1)[1].split("  workflow_call:", 1)[0]
            self.assertEqual(dispatch.strip(), "")
            self.assertIn(f"track: {name}", wrapper)
            self.assertIn("ref: ${{ inputs.ref || github.sha }}", wrapper)
            self.assertIn("uses: ./.github/workflows/benchmark.yml", wrapper)
            self.assertNotIn("pull_request:", wrapper)
            self.assertNotIn("contract_only", wrapper)
        self.assertIn("Setup pinned Lean", workflow)
        self.assertIn("Benchmark certified", workflow)
        self.assertIn("include-hidden-files: true", workflow)
        self.assertIn("if-no-files-found: error", workflow)
        self.assertIn("name: hermite-svp-${{ inputs.track }}-score", workflow)
        self.assertIn('cp ".yukon/$TRACK/score.json"', workflow)
        self.assertIn(".yukon/artifact/.yukon/", workflow)
        self.assertIn("blacksmith-16vcpu-ubuntu-2404", workflow)

    def test_contract_regressions_are_in_trusted_docker_setup(self):
        dockerfile = (ROOT / ".yukon/Dockerfile").read_text()
        self.assertIn("COPY tests/ tests/", dockerfile)
        self.assertIn("+ContractTests:olean", dockerfile)
        self.assertIn("+TuringReference:olean", dockerfile)
        self.assertIn("+RiscvReference:olean", dockerfile)
        self.assertNotIn("COPY submission", dockerfile)
        import verify
        self.assertTrue(all(path in verify.fixed_files() for path in (ROOT / "tests").rglob("*.lean")))
        self.assertTrue(all(path in verify.fixed_files() for path in (ROOT / "theorem").rglob("*.lean")))
        for track in ("Turing", "Riscv"):
            self.assertIn(ROOT / f".yukon/{track}Reference.lean.in", verify.fixed_files())


if __name__ == "__main__":
    unittest.main()
