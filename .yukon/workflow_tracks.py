"""Bind each official dispatch to the dimension in Yukon's evaluation policies."""

import json
import os
import re
import subprocess

from tracks import get_track
from verify import evaluation_fields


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
        return get_track(manual)
    if manual:
        raise ValueError("An explicit track cannot override the dispatched evaluation policy.")
    if not re.fullmatch(r"refs/heads/submissions/[^/]+", ref):
        raise ValueError("Yukon evaluation requires a submission ref.")
    dimension = json.loads(evaluation)["policies"]["scoring"]["n"]
    track = get_track(f"dim-{dimension}")
    evaluation_fields(track)
    return track


if __name__ == "__main__":
    track = dispatch()
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
        print(f"track={track.name}", file=output)
