"""Initialize an empty scalar leaderboard on its pinned Yukon baseline branch only."""

import json
import os
from pathlib import Path
import subprocess

from tracks import get_track
from verify import MAX_CYCLE_BOUND
from workflow_tracks import dispatch


def initialize(env):
    name, baseline = dispatch(env)
    if not baseline:
        raise ValueError('An empty starting score is only valid on a pinned Yukon baseline ref.')
    track = get_track(name)
    # Use the pinned git tree. Even a partial starter must go through proof verification.
    entry = subprocess.check_output(['git', 'ls-tree', '-z', env['GITHUB_SHA'], '--', track.source])
    if track.dimension <= 8 or entry:
        return False
    path = Path(track.score)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({
        'score': MAX_CYCLE_BOUND + 1,
        'metrics': {'status': 'unsolved', 'certified': False, 'track': name, 'dimension': track.dimension},
    }, indent=2) + '\n')
    return True


if __name__ == '__main__':
    empty = initialize(os.environ)
    with open(os.environ['GITHUB_OUTPUT'], 'a', encoding='utf-8') as stream:
        stream.write(f'empty={str(empty).lower()}\n')
