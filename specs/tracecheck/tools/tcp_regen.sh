#!/bin/bash
# Regenerate the TCP (and, for Internet captures, IP) trace modules.
#   tcp_regen.sh [DATA]                 loopback: DATA/linux-loopback.json
#   tcp_regen.sh --internet CAPTURE...  captures of tcp_capture.py --targets
#     (made on a host with tcp_netns.sh: the targets are tcp_targets_clean.json,
#     and tcp_targets_lossy.json under `tcp_netns.sh netem 'loss 3% delay 25ms 5ms' 0.03`)
set -euo pipefail

pkg=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
work=$(cd -- "$pkg/../../.." && pwd)
source "$work/cand6j-env.sh"

lean=(systemd-run --user --scope --quiet --slice=fictionet-lean.slice -p MemoryMax=20G
      /home/souvik/.elan/bin/lake)
cd "$pkg"

if [ "${1:-}" = --internet ]; then
  shift
  data="$work/tracecheck-data/tcp"
  # The kernel.org ChangeLog downloads carry developers' names and addresses.
  exclude=bulkMirrorsEdgeKernelOrg,lossBulkMirrorsEdgeKernelOrg
  python3 -I tools/tcp_to_lean.py --internet . "$@" --exclude "$exclude"
  python3 -I tools/ip_to_lean.py . "$@" --exclude "$exclude"
  "${lean[@]}" build TcpTrace IpTrace --wfail 2>&1 | tee "$data/internet-eval.log"
  python3 -I tools/tcp_to_lean.py --internet . "$@" --exclude "$exclude" \
    --verdicts "$data/internet-eval.log"
  python3 -I tools/ip_to_lean.py . "$@" --exclude "$exclude" --verdicts "$data/internet-eval.log"
  exit
fi

data=${1:-"$work/tracecheck-data/tcp"}
mkdir -p TcpTrace/Traces
"${lean[@]}" build TcpTrace.Diagnose --wfail
python3 -I tools/tcp_to_lean.py "$data/linux-loopback.json" "$data/EvalLinux.lean"
"${lean[@]}" env lean "$data/EvalLinux.lean" > "$data/verdicts-linux.txt"
python3 -I tools/tcp_to_lean.py "$data/linux-loopback.json" TcpTrace/Traces/Linux.lean \
  --verdicts "$data/verdicts-linux.txt"
