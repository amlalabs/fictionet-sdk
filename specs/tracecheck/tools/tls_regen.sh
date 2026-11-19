#!/bin/bash
set -euo pipefail

pkg=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
work=$(cd -- "$pkg/../../.." && pwd)
data=${1:-"$work/tracecheck-data/tls/openssl-run"}
deps=${2:-"$work/tracecheck-data/deps"}
source "$work/cand6j-env.sh"
export PYTHONPATH="$deps"

lean=(systemd-run --user --scope --quiet --slice=fictionet-lean.slice -p MemoryMax=20G
      /home/souvik/.elan/bin/lake)
cd "$pkg"
mkdir -p TlsTrace/Traces
"${lean[@]}" build TlsTrace.Diagnose --wfail
python3 tools/tls_to_lean.py "$data" "$data/EvalOpenSSL.lean"
"${lean[@]}" env lean "$data/EvalOpenSSL.lean" > "$data/verdicts.txt"
python3 tools/tls_to_lean.py "$data" TlsTrace/Traces/OpenSSL.lean --verdicts "$data/verdicts.txt"
