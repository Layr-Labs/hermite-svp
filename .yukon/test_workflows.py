"""Check that each official run and pull request verifies the intended dimension."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from pr_scope import batches, pr_tracks

ROOT = Path(__file__).resolve().parent.parent


class WorkflowTests(unittest.TestCase):
    def test_manifest_runs_each_dimension_on_three_ordered_objectives(self):
        from generate_manifest import render

        content = (ROOT / 'benchmark.json').read_text()
        self.assertEqual(content, render())
        manifest = json.loads(content)
        self.assertEqual(manifest['schemaVersion'], 2)
        self.assertEqual(len(manifest['tracks']), 1023)
        for n, track in enumerate(manifest['tracks'], 2):
            name = f'dim-{n}'
            self.assertEqual(track['name'], name)
            self.assertEqual(track['mode'], 'pareto')
            self.assertEqual(track['objectives'], [{'name': k, 'direction': '-'} for k in ('W', 'S', 'gamma')])
            self.assertEqual(track['paretoPolicies'], {'scoring': {'n': n}, 'validity': {'n': n}})
            self.assertEqual(track['editablePaths'], [f'submission/{name}'])
            self.assertEqual(track['benchmarkCommand'], ['bash', '.yukon/run.sh', '--track', name])
            self.assertEqual(track['scorePath'], f'.yukon/{name}/{name}-score.json')

    def test_official_workflow_uploads_a_judgment_even_if_the_proof_is_rejected(self):
        runner = json.loads((ROOT / 'benchmark.json').read_text())['tracks'][0]['runner']
        workflow = (ROOT / '.github/workflows' / runner['workflow']).read_text()
        self.assertIn('YUKON_EVALUATION: ${{ inputs.yukon_evaluation }}', workflow)
        self.assertIn('bash .yukon/run.sh --track "$track"', workflow)
        self.assertIn('cp ".yukon/$TRACK/$TRACK-score.json" "$dest/"', workflow)
        self.assertIn('if [ -f ".yukon/$TRACK/accepted.json" ]; then', workflow)
        self.assertIn(f"name: {runner['scoreArtifactName']}", workflow)
        self.assertIn('include-hidden-files: true', workflow)
        self.assertIn('if-no-files-found: error', workflow)

    def test_pr_runs_the_same_verifier_on_the_exact_head_and_requires_acceptance(self):
        workflow = (ROOT / '.github/workflows/benchmark.yml').read_text()
        pr = (ROOT / '.github/workflows/test-pr.yml').read_text()
        self.assertIn('  pull_request:\n  workflow_dispatch:', pr)
        self.assertIn('uses: ./.github/workflows/benchmark.yml', pr)
        self.assertIn('pr_tracks: ${{ matrix.tracks }}', pr)
        self.assertIn('ref: ${{ github.event.pull_request.head.sha || github.sha }}', workflow)
        self.assertIn('test -s ".yukon/$track/accepted.json"', workflow)

    def test_pr_checks_changed_tracks_and_only_delegates_single_track_same_repo_bot(self):
        head = {'ref': 'submissions/123', 'sha': 'b' * 40, 'repo': {'full_name': 'org/bench'}}
        event = {'repository': {'full_name': 'ORG/bench'},
                 'pull_request': {'head': head, 'base': {'sha': 'a' * 40}, 'user': {'type': 'Bot'}}}
        with patch('pr_scope.subprocess.check_output') as diff:
            for changes, expected in [
                (b'submission/dim-400/claim.json\0submission/dim-400/RiscvMain.lean\0', []),
                (b'submission/dim-400/claim.json\0theorem/Challenge.lean\0', ['dim-2', 'dim-4', 'dim-400']),
                (b'submission/dim-1024/claim.json\0submission/dim-3/claim.json\0', ['dim-3', 'dim-1024']),
                (b'submission/RiscvMain.lean\0', ['dim-2', 'dim-4']),
            ]:
                with self.subTest(changes=changes):
                    diff.return_value = changes
                    self.assertEqual(pr_tracks(event), expected)
            self.assertIn('--no-renames', diff.call_args.args[0])
            self.assertIn('a' * 40 + '...' + 'b' * 40, diff.call_args.args[0])
            diff.return_value = b'submission/dim-400/claim.json\0'
            for target, replacement in [
                (head, {'repo': {'full_name': 'fork/bench'}}), (head, {'ref': 'feature'}),
                (head, {'ref': 'submissions/nested/pr'}), (event['pull_request'], {'user': {'type': 'User'}}),
            ]:
                with self.subTest(replacement=replacement), patch.dict(target, replacement):
                    self.assertEqual(pr_tracks(event), ['dim-400'])

    def test_matrix_batches_retain_all_changed_tracks(self):
        tracks = [f'dim-{n}' for n in range(2, 1025)]
        groups = batches(tracks)
        self.assertLessEqual(len(groups), 256)
        self.assertEqual([name for group in groups for name in group.split()], tracks)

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


class DispatchTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        def git(*args):
            return subprocess.check_output(['git', *args], cwd=self.root, text=True).strip()
        git('init', '-q')
        git('config', 'user.name', 'Test Author')
        git('config', 'user.email', 'test@example.invalid')
        partial = self.root / 'submission/dim-7'
        partial.mkdir(parents=True)
        (partial / 'claim.json').write_text('{}')
        git('add', 'submission')
        git('commit', '--no-gpg-sign', '-qm', 'Add a partial candidate')
        self.sha = git('rev-parse', 'HEAD')

    def route(self, n, ref, *, fields=None, manual='', policy=None, success=True):
        request = {'policies': policy or {'scoring': {'n': n}, 'validity': {'n': n}},
                   'fields': fields or {'scores': True, 'validity': True}}
        output = self.root / 'output'
        output.write_text('')
        env = {**os.environ, 'GITHUB_REF': 'refs/heads/' + ref, 'GITHUB_SHA': self.sha,
               'GITHUB_OUTPUT': str(output), 'YUKON_EVALUATION': '' if n is None else json.dumps(request),
               'INPUT_TRACK': manual}
        result = subprocess.run([sys.executable, str(ROOT / '.yukon/workflow_tracks.py')],
                                cwd=self.root, env=env, capture_output=True, text=True)
        if not success:
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(output.read_text(), '')
            return
        self.assertEqual(result.returncode, 0, result.stderr)
        return dict(line.split('=', 1) for line in output.read_text().splitlines())

    def test_submission_routes_from_policy_even_with_identical_or_absent_candidate(self):
        for n in (2, 400, 1024):
            self.assertEqual(self.route(n, 'submissions/id'), {'track': f'dim-{n}', 'empty': 'false'})
        self.route(400, 'submissions/id', manual='dim-2', success=False)
        self.route(2, 'submissions/id', policy={'scoring': {'n': 2}, 'validity': {'n': 3}}, success=False)
        self.route(None, 'submissions/id', manual='dim-2', success=False)
        self.assertFalse((self.root / '.yukon').exists())

    def test_only_missing_nonstarter_on_exact_baseline_ref_initializes_without_score(self):
        for n in (2, 4, 7):
            self.assertEqual(self.route(n, f'yukon/baseline/{self.sha}/dim-{n}')['empty'], 'false')
        name = 'dim-1024'
        ref = f'yukon/baseline/{self.sha}/{name}'
        self.route(1024, ref.replace(self.sha, '0' * 40), success=False)
        self.route(400, ref, success=False)
        self.assertFalse((self.root / '.yukon').exists())
        for scores, validity in [(True, True), (False, True), (True, False)]:
            fields = {'scores': scores, 'validity': validity}
            self.assertEqual(self.route(1024, ref, fields=fields), {'track': name, 'empty': 'true'})
            directory = self.root / '.yukon' / name
            data = json.loads((directory / f'{name}-score.json').read_text())
            self.assertEqual(data['metrics'], {'status': 'empty', 'certified': False, 'n': 1024})
            self.assertEqual('valid' in data, validity)
            self.assertEqual('scores' in data, scores)
            if scores:
                self.assertIsNone(data['scores'])
            if validity:
                self.assertTrue(data['valid'])
            self.assertFalse((directory / 'accepted.json').exists())

    def test_manual_dispatch_accepts_only_a_canonical_explicit_track(self):
        self.assertEqual(self.route(None, 'main', manual='dim-23'), {'track': 'dim-23', 'empty': 'false'})
        self.route(None, 'main', success=False)
        self.route(None, 'main', manual='dim-023', success=False)


if __name__ == '__main__':
    unittest.main()
