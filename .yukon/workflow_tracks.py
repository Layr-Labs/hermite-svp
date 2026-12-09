"""Bind each official dispatch to the dimension in Yukon's evaluation policies."""

import json
import os
from pathlib import Path
import re
import subprocess

from tracks import get_track
from verify import evaluation_fields, write_json_atomic


def dispatch():
    ref, sha = os.environ["GITHUB_REF"], os.environ["GITHUB_SHA"]
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if not re.fullmatch(r"[0-9a-f]{40}", sha) or head != sha:
        raise ValueError("Expected to check out the exact dispatched commit.")
    manual = os.environ.get("INPUT_TRACK")
    evaluation = os.environ.get("YUKON_EVALUATION")
    if not evaluation:
        if not manual or ref.startswith(("refs/heads/yukon/", "refs/heads/submissions/")):
            raise ValueError("Yukon dispatch requires an evaluation policy. Select a track for manual runs.")
        return get_track(manual), False
    if manual:
        raise ValueError("An explicit track cannot override the dispatched evaluation policy.")
    dimension = json.loads(evaluation)["policies"]["scoring"]["n"]
    track = get_track(f"dim-{dimension}")
    fields = evaluation_fields(track)
    if re.fullmatch(r"refs/heads/submissions/[^/]+", ref):
        return track, False
    if ref != f"refs/heads/yukon/baseline/{sha}/{track.name}":
        raise ValueError("The Yukon baseline ref must match the source SHA and policy dimension.")

    # No candidate, including a partial or malformed starter, can use this shortcut.
    entry = subprocess.check_output(["git", "ls-tree", "-z", sha, "--", track.source])
    if entry or track.dimension in (2, 4):
        return track, False
    score = Path(track.score)
    score.parent.mkdir(parents=True, exist_ok=True)
    Path(track.receipt).unlink(missing_ok=True)
    judgment = {"metrics": {"n": dimension, "status": "empty", "certified": False}}
    if fields["validity"]:
        judgment["valid"] = True
    if fields["scores"]:
        judgment["scores"] = None
    write_json_atomic(score, judgment)
    return track, True


if __name__ == "__main__":
    track, empty = dispatch()
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
        print(f"track={track.name}", file=output)
        print(f"empty={str(empty).lower()}", file=output)
