#!/usr/bin/env bash
# Prepare Bubblewrap on the Linux x86-64 GitHub Actions runner.
set -euo pipefail
check_sandbox() {
  bwrap --ro-bind / / --unshare-all --die-with-parent --new-session -- /bin/true
}
# Provisioned runners can verify an image without contacting Ubuntu mirrors.
if command -v bwrap && command -v zstd && check_sandbox; then
    exit 0
fi
for delay in 0 10 30; do
    sleep "$delay"
    if sudo apt-get -o APT::Update::Error-Mode=any update &&
       sudo apt-get install -y --no-install-recommends bubblewrap zstd apparmor-profiles; then
        break
    fi
    if [[ "$delay" == 30 ]]; then
        exit 1
    fi
done
if ! check_sandbox; then
  sudo apparmor_parser -r /usr/share/apparmor/extra-profiles/bwrap-userns-restrict
  check_sandbox
fi
