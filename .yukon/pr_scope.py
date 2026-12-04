"""Recognize submission-only PRs already covered by Yukon's official dispatch."""

import json
import os
from pathlib import Path
import re
import subprocess


def delegated_to_yukon(event):
    pr = event["pull_request"]
    head = pr["head"]
    if (pr["user"]["type"] != "Bot"
            or head["repo"]["full_name"].casefold() != event["repository"]["full_name"].casefold()
            or not re.fullmatch(r"submissions/[^/]+", head["ref"])):
        return False
    # Include removals and both sides of renames; paths may contain whitespace or newlines.
    changes = subprocess.check_output([
        "git", "diff", "--no-ext-diff", "--no-textconv", "--no-renames", "--name-only", "-z",
        f"{pr['base']['sha']}...{head['sha']}", "--",
    ])
    paths = changes.rstrip(b"\0").split(b"\0")
    return bool(changes) and all(path.startswith(b"submission/") for path in paths)


if __name__ == "__main__":
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    delegated = delegated_to_yukon(event)
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
        print(f"delegated={str(delegated).lower()}", file=stream)
