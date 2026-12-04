"""Exercise the production benchmark workflows and score-artifact routing."""

import json
from pathlib import Path
import unittest

ROOT = Path(__file__).parent.parent


class WorkflowTests(unittest.TestCase):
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
        self.assertEqual(manifest["schemaVersion"], 1)
        self.assertNotIn("tracks", manifest)
        self.assertEqual(manifest["editablePaths"], ["submission-riscv"])
        self.assertEqual(manifest["scorePath"], ".yukon/riscv/score.json")
        self.assertEqual(manifest["setupCommand"], ["bash", ".yukon/setup.sh"])
        self.assertEqual(manifest["benchmarkCommand"], ["bash", ".yukon/run.sh"])
        self.assertEqual(manifest["runner"]["workflow"], "benchmark.yml")
        self.assertIn("  workflow_dispatch:\n  workflow_call:", workflow)
        self.assertIn("ref: ${{ inputs.ref || github.sha }}", workflow)
        self.assertNotIn("pull_request:", workflow)
        self.assertIn("include-hidden-files: true", workflow)
        self.assertIn("if-no-files-found: error", workflow)
        self.assertIn("name: " + manifest["runner"]["scoreArtifactName"], workflow)
        self.assertIn('cp "' + manifest["scorePath"] + '"', workflow)
        self.assertIn(".yukon/artifact/.yukon/riscv/", workflow)
        self.assertIn("blacksmith-16vcpu-ubuntu-2404", workflow)

    def test_pr_and_manual_runs_use_the_candidate_commit(self):
        manifest = json.loads((ROOT / "benchmark.json").read_text())
        pr = (ROOT / ".github/workflows/test-pr.yml").read_text()
        self.assertIn("  pull_request:\n  workflow_dispatch:", pr)
        self.assertIn("uses: ./.github/workflows/" + manifest["runner"]["workflow"], pr)
        self.assertIn("ref: ${{ github.event.pull_request.head.sha || github.sha }}", pr)
        self.assertIn("if: needs.changes.outputs.benchmark == 'true'", pr)

    def test_contract_regressions_are_in_trusted_docker_setup(self):
        dockerfile = (ROOT / ".yukon/Dockerfile").read_text()
        self.assertIn("COPY tests/ tests/", dockerfile)
        self.assertIn("+ContractTests:olean", dockerfile)
        self.assertIn("+RiscvReference:olean", dockerfile)
        self.assertNotIn("COPY submission", dockerfile)
        import verify
        self.assertTrue(all(path in verify.fixed_files() for path in (ROOT / "tests").rglob("*.lean")))
        self.assertTrue(all(path in verify.fixed_files() for path in (ROOT / "theorem").rglob("*.lean")))
        self.assertIn(ROOT / ".yukon/RiscvReference.lean.in", verify.fixed_files())


if __name__ == "__main__":
    unittest.main()
