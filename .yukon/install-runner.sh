#!/usr/bin/env bash
# Prepare Bubblewrap on the Linux x86-64 GitHub Actions runner.
set -euo pipefail
sudo apt-get update
sudo apt-get install -y --no-install-recommends bubblewrap zstd apparmor-profiles
check_sandbox() {
  bwrap --ro-bind / / --unshare-all --die-with-parent --new-session -- /bin/true
}
if ! check_sandbox; then
  sudo apparmor_parser -r /usr/share/apparmor/extra-profiles/bwrap-userns-restrict
  check_sandbox
fi
