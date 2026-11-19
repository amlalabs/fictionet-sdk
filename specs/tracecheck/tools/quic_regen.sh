#!/bin/bash
set -euo pipefail

pkg=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
work=$(cd -- "$pkg/../../.." && pwd)
data=${1:-"$work/tracecheck-data/quic/local-run"}
source "$work/cand6j-env.sh"

lean=(systemd-run --user --scope --quiet --slice=fictionet-lean.slice -p MemoryMax=20G
      /home/souvik/.elan/bin/lake)
cd "$pkg"
mkdir -p QuicTrace/Traces
"${lean[@]}" build QuicTrace.Diagnose --wfail
python3 -I tools/quic_to_lean.py local "$data" "$data/EvalQuic.lean"
"${lean[@]}" env lean "$data/EvalQuic.lean" > "$data/verdicts-quic.txt"
python3 -I tools/quic_to_lean.py local "$data" QuicTrace/Traces/Local.lean \
  --verdicts "$data/verdicts-quic.txt"
