#!/usr/bin/env bash
# Rebuild and check ZF172 on top of google-deepmind/cryptids at commit 7089d03.
# Requires git, elan and about 10 GB of free memory for the largest module.
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
WORK="${1:-$HERE/build}"
mkdir -p "$WORK"
cd "$WORK"
[ -d cryptids ] || git clone https://github.com/google-deepmind/cryptids.git
cd cryptids
git checkout --quiet 7089d0339824ea5ef3df38819ebb4bf93b18fb56
git apply "$HERE/cryptids_zf172.patch"
cmp third_party/jamesyc_busybeaver/machine.txt "$HERE/data/zf172.tm"
lake exe cache get
lake build Challenge Cryptids.Zf173 Cryptids.Semantics.PA.Zf173
lake comparator --config comparator/zf_173_constructive.json
lake comparator --config comparator/zf_173.json
lake comparator --config comparator/pa_semantics.json
