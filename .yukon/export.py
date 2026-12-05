"""Export configured declarations plus Comparator's required primitives."""

import json
from pathlib import Path
import subprocess
import sys

config = json.loads(Path("/workspace/.yukon/comparator-riscv.json").read_text())
module, = sys.argv[1:]
if module not in (config["challenge_module"], config["solution_module"]):
    raise ValueError("Expected the reference or submission module from the Comparator configuration.")
targets = (Path("/opt/export-primitives.txt").read_text().split()
           + config["theorem_names"] + config.get("definition_names", []))
subprocess.run(
    ["lake", "env", "/opt/lean4export/.lake/build/bin/lean4export", module, "--", *targets],
    check=True,
)
