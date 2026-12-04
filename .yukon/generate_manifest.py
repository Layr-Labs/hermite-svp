"""Render Yukon's explicit schema-v2 tracks from the verifier's dimension roster."""

import argparse
import json
from pathlib import Path

from tracks import TRACKS

MANIFEST = Path(__file__).resolve().parent.parent / 'benchmark.json'


def manifest_track(track):
    return {
        'name': track.name,
        'description': (f'Find a nonzero vector of length at most sqrt({track.dimension}) '
                        f'times covolume^(1/{track.dimension}) for every '
                        f'full-rank integer basis in dimension {track.dimension} with entry '
                        'magnitudes below 2^16. Minimize certified worst-case RV64IM cycles.'),
        'category': 'lean',
        'mode': 'scalar',
        'direction': '-',
        'editablePaths': [track.source],
        'setupCommand': ['bash', '.yukon/setup.sh', '--track', track.name],
        'benchmarkCommand': ['bash', '.yukon/run.sh', '--track', track.name],
        'scorePath': track.score,
        'maxSubmissionBytes': 32 * 1024 * 1024,
        'runner': {
            'provider': 'github-actions',
            'workflow': 'benchmark.yml',
            'scoreArtifactName': 'hermite-svp-riscv-score',
            'maxConcurrentWorkflows': 1,
        },
    }


def render():
    # Keep each track readable as a single record and the manifest under 1 MiB.
    records = (json.dumps(manifest_track(track), separators=(',', ':'))
               for track in TRACKS.values())
    return ('{\n  "schemaVersion": 2,\n  "name": "hermite-svp",\n  "tracks": [\n    '
            + ',\n    '.join(records) + '\n  ]\n}\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Check the committed manifest.')
    args = parser.parse_args()
    content = render()
    if args.check:
        if MANIFEST.read_text() != content:
            raise SystemExit('Regenerate benchmark.json with python3 .yukon/generate_manifest.py.')
    else:
        MANIFEST.write_text(content)
