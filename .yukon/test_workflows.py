"""Keep the single Pareto contract in sync with the official and PR workflows."""

import json
from pathlib import Path
import unittest
from unittest.mock import patch

from pr_scope import delegated_to_yukon

ROOT = Path(__file__).resolve().parent.parent


class WorkflowTests(unittest.TestCase):
    def test_manifest_runs_one_program_on_three_ordered_objectives(self):
        manifest = json.loads((ROOT / 'benchmark.json').read_text())
        self.assertEqual(manifest['schemaVersion'], 1)
        self.assertNotIn('tracks', manifest)
        self.assertEqual(manifest['mode'], 'pareto')
        self.assertEqual(manifest['objectives'], [
            {'name': 'W', 'direction': '-'},
            {'name': 'S', 'direction': '-'},
            {'name': 'gamma', 'direction': '-'},
        ])
        self.assertEqual(manifest['editablePaths'], ['submission'])
        self.assertEqual(manifest['setupCommand'], ['bash', '.yukon/setup.sh'])
        self.assertEqual(manifest['benchmarkCommand'], ['bash', '.yukon/run.sh'])
        self.assertEqual(manifest['scorePath'], '.yukon/score.json')

    def test_official_workflow_uploads_a_judgment_even_if_the_proof_is_rejected(self):
        manifest = json.loads((ROOT / 'benchmark.json').read_text())
        workflow = (ROOT / '.github/workflows' / manifest['runner']['workflow']).read_text()
        self.assertIn('YUKON_EVALUATION: ${{ inputs.yukon_evaluation }}', workflow)
        self.assertEqual(workflow.count('run: bash .yukon/run.sh'), 1)
        self.assertIn('cp .yukon/score.json .yukon/artifact/.yukon/', workflow)
        self.assertIn('if [ -f .yukon/accepted.json ]; then', workflow)
        self.assertIn(f"name: {manifest['runner']['scoreArtifactName']}", workflow)
        self.assertIn('include-hidden-files: true', workflow)
        self.assertIn('if-no-files-found: error', workflow)
        self.assertNotIn('check-submission', workflow)

    def test_pr_runs_the_same_verifier_on_the_exact_head_and_requires_acceptance(self):
        workflow = (ROOT / '.github/workflows/benchmark.yml').read_text()
        pr = (ROOT / '.github/workflows/test-pr.yml').read_text()
        self.assertIn('  pull_request:\n  workflow_dispatch:', pr)
        self.assertIn("needs.scope.result == 'skipped' || needs.scope.outputs.delegated == 'false'", pr)
        self.assertIn('uses: ./.github/workflows/benchmark.yml', pr)
        self.assertIn('require_receipt: true', pr)
        self.assertIn('ref: ${{ github.event.pull_request.head.sha || github.sha }}', workflow)
        self.assertIn('if: inputs.require_receipt\n        run: test -s .yukon/accepted.json', workflow)

    def test_only_same_repo_bot_submission_prs_with_exclusively_editable_changes_delegate(self):
        head = {'ref': 'submissions/123', 'sha': 'b' * 40, 'repo': {'full_name': 'org/bench'}}
        event = {'repository': {'full_name': 'ORG/bench'},
                 'pull_request': {'head': head, 'base': {'sha': 'a' * 40}, 'user': {'type': 'Bot'}}}
        with patch('pr_scope.subprocess.check_output') as diff:
            for changes, delegated in [
                (b'submission/claim.json\0submission/RiscvMain.lean\0', True),
                (b'submission/claim.json\0theorem/Challenge.lean\0', False),
                (b'submission-old/file\0', False),
                (b'', False),
            ]:
                with self.subTest(changes=changes):
                    diff.return_value = changes
                    self.assertEqual(delegated_to_yukon(event), delegated)
            self.assertIn('--no-renames', diff.call_args.args[0])
            self.assertIn('a' * 40 + '...' + 'b' * 40, diff.call_args.args[0])
            for target, replacement in [
                (head, {'repo': {'full_name': 'fork/bench'}}), (head, {'ref': 'feature'}),
                (head, {'ref': 'submissions/nested/pr'}), (event['pull_request'], {'user': {'type': 'User'}}),
            ]:
                with self.subTest(replacement=replacement), patch.dict(target, replacement):
                    diff.reset_mock()
                    self.assertFalse(delegated_to_yukon(event))
                    diff.assert_not_called()

    def test_docker_compiles_protected_contracts_without_candidate_files(self):
        from verify import fixed_files

        docker = (ROOT / '.yukon/Dockerfile').read_text()
        for target in ('+ContractTests:olean', '+RiscvReference:olean', '+RiscvMachineTests:olean'):
            self.assertIn(target, docker)
        self.assertNotIn('COPY submission', docker)
        fixed = set(fixed_files())
        for folder in ('theorem', 'tests'):
            self.assertIn(f'COPY {folder}/ {folder}/', docker)
            self.assertTrue(set((ROOT / folder).rglob('*.lean')) <= fixed)
        self.assertIn(ROOT / '.yukon/RiscvReference.lean.in', fixed)


if __name__ == '__main__':
    unittest.main()
