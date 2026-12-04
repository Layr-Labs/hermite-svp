"""The manifest, production workflow and unsolved baseline use the same score contract."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import empty_baseline
import generate_manifest
import verify

ROOT = Path(__file__).resolve().parent.parent


class WorkflowTests(unittest.TestCase):
    def test_every_dimension_has_exactly_one_independent_manifest_entry(self):
        text = (ROOT / 'benchmark.json').read_text()
        self.assertEqual(text, generate_manifest.render())
        manifest = json.loads(text)
        self.assertEqual(manifest['schemaVersion'], 2)
        self.assertEqual(len(manifest['tracks']), 1023)
        names = [f'dim-{n}' for n in range(2, 1025)]
        self.assertEqual([entry['name'] for entry in manifest['tracks']], names)
        for entry, name in zip(manifest['tracks'], names):
            with self.subTest(track=name):
                self.assertEqual(entry['editablePaths'], [f'submissions/{name}'])
                self.assertEqual(entry['scorePath'], f'.yukon/{name}/{name}-score.json')
                self.assertEqual(entry['benchmarkCommand'], ['bash', '.yukon/run.sh', '--track', name])
                self.assertEqual(entry['setupCommand'], ['bash', '.yukon/setup.sh', '--track', name])
                self.assertEqual((entry['mode'], entry['direction']), ('scalar', '-'))
                self.assertEqual(entry['runner']['workflow'], 'benchmark.yml')
                self.assertEqual(entry['runner']['scoreArtifactName'], 'hermite-svp-riscv-score')

    def test_production_candidates_and_existing_baselines_require_fresh_verification(self):
        workflow = (ROOT / '.github/workflows/benchmark.yml').read_text()
        self.assertIn("if: steps.scope.outputs.baseline == 'true'", workflow)
        self.assertIn("if: needs.select.outputs.empty != 'true'", workflow)
        job = workflow.split('\n  benchmark:\n', 1)[1]
        steps = job.split('    steps:\n')[1]
        self.assertNotIn('if:', steps)
        self.assertIn('ref: ${{ github.sha }}', steps)
        self.assertIn('bash .yukon/run.sh --track "$TRACK"', steps)
        self.assertIn('".yukon/$TRACK/$TRACK-score.json" ".yukon/$TRACK/accepted.json"', steps)
        self.assertIn('name: hermite-svp-riscv-score', steps)
        self.assertIn('include-hidden-files: true', steps)
        self.assertIn('if-no-files-found: error', steps)
        self.assertLess(steps.index('check-submission'), steps.index('bash .yukon/setup.sh'))

    def test_pr_verifies_a_checkout_of_the_head_and_selected_tracks(self):
        pr = (ROOT / '.github/workflows/test-pr.yml').read_text()
        self.assertIn('  pull_request:\n  workflow_dispatch:', pr)
        scope, verify = pr.split('\n  verify:\n', 1)
        for job in (scope, verify):
            self.assertIn('ref: ${{ github.event.pull_request.head.sha || github.sha }}', job)
        self.assertIn('python3 .yukon/workflow_tracks.py pr', scope)
        self.assertIn('batches: ${{ steps.scope.outputs.batches }}', scope)
        self.assertIn("needs: scope\n    if: needs.scope.outputs.batches != '[]'", verify)
        self.assertIn('include: ${{ fromJSON(needs.scope.outputs.batches) }}', verify)
        self.assertIn('fail-fast: false', verify)
        self.assertIn('max-parallel: 4', verify)
        self.assertIn('TRACKS: ${{ matrix.tracks }}', verify)
        self.assertIn("['bash', '.yukon/run.sh', '--track', track]", verify)

    def test_docker_compiles_protected_contracts_without_candidate_files(self):
        docker = (ROOT / '.yukon/Dockerfile').read_text()
        for target in ('+ContractTests:olean', '+RiscvReference:olean', '+RiscvMachineTests:olean'):
            self.assertIn(target, docker)
        self.assertNotIn('COPY submission', docker)
        fixed = set(verify.fixed_files())
        for folder in ['incumbent', 'theorem', 'tests']:
            self.assertTrue(set((ROOT / folder).rglob('*.lean')) <= fixed)
        self.assertIn(ROOT / '.yukon/RiscvReference.lean.in', fixed)

    def test_empty_baseline_only_initializes_a_pinned_track_without_any_entry(self):
        with tempfile.TemporaryDirectory() as directory:
            # Existing, incomplete and absent entries in an actual pinned Git tree.
            repo = Path(directory)
            for dim in (2, 19):
                path = repo / f'submissions/dim-{dim}/README.md'
                path.parent.mkdir(parents=True)
                path.write_text('partial entry')
            def git(*args):
                return subprocess.check_output(['git', '-C', directory, *args]).decode().strip()
            git('init', '-q')
            git('add', 'submissions')
            git('-c', 'user.name=Test', '-c', 'user.email=test@example.com',
                'commit', '--no-gpg-sign', '-qm', 'test')
            head = git('rev-parse', 'HEAD')
            previous = Path.cwd()
            try:
                os.chdir(directory)
                for dim in (2, 8, 19):
                    env = {'GITHUB_REF': f'refs/heads/yukon/baseline/{head}/dim-{dim}', 'GITHUB_SHA': head}
                    self.assertFalse(empty_baseline.initialize(env))
                env = {'GITHUB_REF': f'refs/heads/yukon/baseline/{head}/dim-1024', 'GITHUB_SHA': head}
                self.assertTrue(empty_baseline.initialize(env))
                score = json.loads(Path('.yukon/dim-1024/dim-1024-score.json').read_text())
                self.assertEqual(score['score'], 2**48 + 1)
                self.assertEqual(score['metrics']['status'], 'unsolved')
                self.assertIs(score['metrics']['certified'], False)
                self.assertFalse(Path('.yukon/dim-1024/accepted.json').exists())
                with self.assertRaisesRegex(ValueError, 'baseline ref'):
                    empty_baseline.initialize({'GITHUB_REF': 'refs/heads/main', 'GITHUB_SHA': head,
                                               'INPUT_TRACK': 'dim-1024'})
            finally:
                os.chdir(previous)


if __name__ == '__main__':
    unittest.main()
