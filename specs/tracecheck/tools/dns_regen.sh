#!/bin/bash
# Regenerate the DNS trace modules from the captures in $DATA/dns3: evaluate
# each verdict, then write DnsTrace/Traces/*.lean stating them as theorems.
# The eval files and verdicts go to $OUT (default: the capture directory).
set -eu
DATA=/home/souvik/Projects/amlalabs/.fictionet-comp-work/tracecheck-data
PKG=$(cd "$(dirname "$0")/.." && pwd)
source /home/souvik/Projects/amlalabs/.fictionet-comp-work/cand6j-env.sh
C=$DATA/dns3
OUT=${OUT:-$C}
mkdir -p $OUT
mkdir -p $PKG/DnsTrace/Traces

gen() {
  local name=$1; shift
  python3 -I $PKG/tools/dns_to_lean.py eval $OUT/Eval$name.lean DnsTrace.Traces.$name "$@"
  (cd $PKG && systemd-run --user --scope --quiet --slice=fictionet-lean.slice -p MemoryMax=20G \
    ~/.elan/bin/lake env lean $OUT/Eval$name.lean) > $OUT/verdicts-$name.txt
  python3 -I $PKG/tools/dns_to_lean.py emit $PKG/DnsTrace/Traces/$name.lean DnsTrace.Traces.$name \
    $OUT/verdicts-$name.txt "$@"
}

gen Cloudflare "$C/cloudflare.jsonl:1:20:cf:dig 9.20.29:Cloudflare 1.1.1.1" \
  "$C/cloudflare.jsonl:21:26:cfDelv:delv 9.20.29:Cloudflare 1.1.1.1"
gen Google "$C/google.jsonl:1:21:gg:dig 9.20.29:Google 8.8.8.8" \
  "$C/google.jsonl:22:29:ggGo:the Go 1.27.1 resolver:Google 8.8.8.8"
gen Quad9 "$C/quad9.jsonl:1:21:q9:dig 9.20.29:Quad9 9.9.9.9"
gen Bind "$C/bind.jsonl:1:23:bind:dig 9.20.29:BIND 9.20.29 (local, authoritative)" \
  "$C/bind.jsonl:24:35:bindGo:the Go 1.27.1 resolver:BIND 9.20.29 (local, authoritative)" \
  "$C/bind.jsonl:36:40:bindCrafted:tools/dns_crafted.py:BIND 9.20.29 (local, authoritative)"
