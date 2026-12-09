"""Select the affected proofs for Test PR, using each track's editable path."""

import json
import os
from pathlib import Path
import re
import subprocess

from tracks import TRACKS, get_track


STARTERS = ("dim-2", "dim-4")
MAX_MATRIX_JOBS = 256
SOURCE_TRACKS = {track.source.encode(): track.name for track in TRACKS.values()}


def pr_tracks(event):
    pr = event["pull_request"]
    head = pr["head"]
    changes = subprocess.check_output([
        "git", "diff", "--no-ext-diff", "--no-textconv", "--no-renames", "--name-only", "-z",
        f"{pr['base']['sha']}...{head['sha']}", "--",
    ])
    tracks = set()
    shared = False
    for path in changes.split(b"\0"):
        if path:
            source = b"/".join(path.split(b"/", 2)[:2])
            if source in SOURCE_TRACKS:
                tracks.add(SOURCE_TRACKS[source])
            else:
                shared = True
    if (len(tracks) == 1 and not shared and pr["user"]["type"] == "Bot"
            and head["repo"]["full_name"].casefold() == event["repository"]["full_name"].casefold()
            and re.fullmatch(r"submissions/[^/]+", head["ref"])):
        return []  # Yukon dispatches the official run for the same single-track PR.
    if shared:
        tracks.update(STARTERS)
    return sorted(tracks, key=lambda name: TRACKS[name].dimension)


def batches(tracks):
    size = max(1, (len(tracks) + MAX_MATRIX_JOBS - 1) // MAX_MATRIX_JOBS)
    return [" ".join(tracks[i:i + size]) for i in range(0, len(tracks), size)]


if __name__ == "__main__":
    if os.environ["GITHUB_EVENT_NAME"] == "pull_request":
        tracks = pr_tracks(json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text()))
    else:
        manual = os.environ.get("INPUT_TRACK")
        tracks = [get_track(manual).name] if manual else STARTERS
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
        print(f"batches={json.dumps(batches(tracks))}", file=output)
