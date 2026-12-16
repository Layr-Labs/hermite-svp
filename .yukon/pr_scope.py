"""Select the affected proofs for Test PR, using each track's editable path."""

import json
import os
from pathlib import Path
import re
import subprocess

from tracks import get_track
import verify


STARTERS = ("dim-2", "dim-4")
MAX_MATRIX_JOBS = 256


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
        if not path:
            continue
        # Check a proposed pin before either starter can fall back to a local build.
        # An unchanged pin may legitimately lag a PR that edits trusted sources.
        if path == os.fsencode(verify.IMAGE_PIN) and os.path.lexists(verify.ROOT / verify.IMAGE_PIN):
            if verify.read_image_pin()["inputs"] != verify.fingerprint(include_pin=False):
                raise ValueError("Stale verifier-image.json. Regenerate the pin for these trusted inputs.")
        directory, _, remainder = path.partition(b"/")
        if directory == b"submission":
            try:
                tracks.add(get_track(os.fsdecode(remainder.split(b"/", 1)[0])))
                continue
            except ValueError:
                pass
        shared = True
    if (len(tracks) == 1 and not shared and pr["user"]["type"] == "Bot"
            and head["repo"]["full_name"].casefold() == event["repository"]["full_name"].casefold()
            and re.fullmatch(r"submissions/[^/]+", head["ref"])):
        return []  # Yukon dispatches the official run for the same single-track PR.
    if shared:
        tracks.update(map(get_track, STARTERS))
    return [track.name for track in sorted(tracks, key=lambda track: track.dimension)]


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
