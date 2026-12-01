"""Export configured declarations plus Comparator's required primitives."""

import json
from pathlib import Path
import subprocess
import sys
from tracks import get_track

track = get_track(sys.argv[1])
module = sys.argv[2]
if module not in (track.reference, track.main):
    raise ValueError("Export module does not belong to the selected track.")
config = json.loads((Path("/workspace") / track.comparator).read_text())
targets = Path("/opt/export-primitives.txt").read_text().split() + config["theorem_names"]
subprocess.run(
    ["lake", "env", "/opt/lean4export/.lake/build/bin/lean4export", module, "--", *targets],
    check=True,
)
