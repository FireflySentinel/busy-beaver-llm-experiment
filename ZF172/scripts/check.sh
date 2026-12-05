#!/usr/bin/env bash
# Build the ZF172 Lean project and judge ZF172/comparator.json with Lean's
# kernel. Requires elan and bubblewrap (for `lake comparator`); the largest
# module needs about 10 GB of memory.
set -euo pipefail
cd "$(dirname "$0")/.."
cmp third_party/jamesyc_busybeaver/machine.txt data/zf172.tm
lake exe cache get
lake build ZF172.Challenge ZF172.Solution
lake comparator --config comparator.json
