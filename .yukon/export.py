"""Export configured declarations plus Comparator's required primitives."""

import json
from pathlib import Path
import subprocess
import sys

config = json.loads(Path("/workspace/comparator.json").read_text())
targets = Path("/opt/export-primitives.txt").read_text().split() + config["theorem_names"]
subprocess.run(
    ["lake", "env", "/opt/lean4export/.lake/build/bin/lean4export", sys.argv[1], "--", *targets],
    check=True,
)
