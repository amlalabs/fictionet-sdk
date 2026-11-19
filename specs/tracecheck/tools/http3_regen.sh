#!/bin/bash
set -euo pipefail

pkg=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
work=$(cd -- "$pkg/../../.." && pwd)
data=${1:-"$work/tracecheck-data/quic/local-run"}
source "$work/cand6j-env.sh"

lean=(systemd-run --user --scope --quiet --slice=fictionet-lean.slice -p MemoryMax=20G
      /home/souvik/.elan/bin/lake)
cd "$pkg"
mkdir -p Http3Trace/Traces
"${lean[@]}" build QuicTrace.Traces.Local Http3Trace.Diagnose --wfail
python3 -I tools/http3_to_lean.py local "$data/EvalHttp3.lean"
"${lean[@]}" env lean "$data/EvalHttp3.lean" > "$data/verdicts-http3.txt"
python3 -I tools/http3_to_lean.py local Http3Trace/Traces/Local.lean --verdicts "$data/verdicts-http3.txt"
