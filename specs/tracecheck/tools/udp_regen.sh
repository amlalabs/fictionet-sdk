#!/bin/bash
# Regenerate UdpTrace/Traces/*.lean from the UDP datagrams of the real DNS
# packet captures (dns_capture_real.sh, converted by dns_pcap.py into $J).
# Two phases:
#   udp_regen.sh eval OUTDIR     write the eval files OUTDIR/Eval*.lean; run
#                                each with Lean (`lake env lean`) and keep its
#                                output as OUTDIR/verdicts-NAME.txt
#   udp_regen.sh emit OUTDIR     write the trace modules from the verdicts
set -eu
J=${J:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/tracecheck-real/udp-dns/json}
PKG=$(cd "$(dirname "$0")/.." && pwd)
MODE=$1
OUT=$2
mkdir -p "$OUT" "$PKG/UdpTrace/Traces"
HOST="Linux 7.0 (Ubuntu 24.04, AWS EC2)"

gen() {
  local name=$1; shift
  if [ "$MODE" = eval ]; then
    python3 -I "$PKG/tools/udp_to_lean.py" eval "$OUT/Eval$name.lean" "UdpTrace.Traces.$name" "$@"
  else
    python3 -I "$PKG/tools/udp_to_lean.py" emit "$PKG/UdpTrace/Traces/$name.lean" \
      "UdpTrace.Traces.$name" "$OUT/verdicts-$name.txt" "$@"
  fi
}

resolver() {
  local name=$1 file=$2 prefix=$3 peer=$4
  gen ${name}1 "$J/$file:1:64:$prefix:$HOST:$peer"
  gen ${name}2 "$J/$file:65:128:$prefix:$HOST:$peer"
  gen ${name}3 "$J/$file:129:192:$prefix:$HOST:$peer"
  gen ${name}4 "$J/$file:193:254:$prefix:$HOST:$peer"
}

resolver Cloudflare cloudflare.udp.jsonl ucf "Cloudflare 1.1.1.1"
resolver Google google.udp.jsonl ugg "Google 8.8.8.8"
resolver Quad9 quad9.udp.jsonl uq9 "Quad9 9.9.9.9"
gen RootTld "$J/root-a.udp.jsonl:1:14:urootA:$HOST:a.root-servers.net" \
  "$J/root-k.udp.jsonl:1:14:urootK:$HOST:k.root-servers.net" \
  "$J/tld-com.udp.jsonl:1:10:utldCom:$HOST:a.gtld-servers.net" \
  "$J/tld-org.udp.jsonl:1:14:utldOrg:$HOST:an org name server"
gen Authoritative "$J/auth-google.udp.jsonl:1:14:uauthGoogle:$HOST:ns1.google.com" \
  "$J/auth-example.udp.jsonl:1:14:uauthExample:$HOST:an example.com name server" \
  "$J/auth-cloudflare.udp.jsonl:1:14:uauthCf:$HOST:a cloudflare.com name server" \
  "$J/auth-wikipedia.udp.jsonl:1:14:uauthWiki:$HOST:a wikipedia.org name server" \
  "$J/auth-akamai.udp.jsonl:1:14:uauthAkamai:$HOST:an akamai.com name server" \
  "$J/auth-amazon.udp.jsonl:1:14:uauthAmazon:$HOST:an amazon.com name server"
gen Iterative "$J/trace.udp.jsonl:1:24:uiter:$HOST:root, TLD and authoritative servers"
