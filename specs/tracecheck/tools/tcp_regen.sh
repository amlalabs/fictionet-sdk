#!/bin/bash
set -euo pipefail

pkg=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
work=$(cd -- "$pkg/../../.." && pwd)
data=${1:-"$work/tracecheck-data/tcp"}
source "$work/cand6j-env.sh"

lean=(systemd-run --user --scope --quiet --slice=fictionet-lean.slice -p MemoryMax=20G
      /home/souvik/.elan/bin/lake)
cd "$pkg"
mkdir -p TcpTrace/Traces
"${lean[@]}" build TcpTrace.Diagnose --wfail
python3 -I tools/tcp_to_lean.py "$data/linux-loopback.json" "$data/EvalLinux.lean"
"${lean[@]}" env lean "$data/EvalLinux.lean" > "$data/verdicts-linux.txt"
python3 -I tools/tcp_to_lean.py "$data/linux-loopback.json" TcpTrace/Traces/Linux.lean \
  --verdicts "$data/verdicts-linux.txt"
