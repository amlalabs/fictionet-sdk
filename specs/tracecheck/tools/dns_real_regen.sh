#!/bin/bash
# Regenerate DnsTrace/Traces/Real/*.lean from packet captures of real DNS
# servers (dns_capture_real.sh, converted by dns_pcap.py into $J).
# Two phases, as dns_regen.sh does in one go:
#   dns_real_regen.sh eval OUTDIR     write the eval files OUTDIR/Eval*.lean;
#                                     run each with Lean (`lake env lean`) and
#                                     keep its output as OUTDIR/verdicts-NAME.txt
#   dns_real_regen.sh emit OUTDIR     write the trace modules from the verdicts
set -eu
J=${J:-/home/souvik/Projects/amlalabs/.fictionet-comp-work/tracecheck-real/udp-dns/json}
PKG=$(cd "$(dirname "$0")/.." && pwd)
MODE=$1
OUT=$2
mkdir -p "$OUT" "$PKG/DnsTrace/Traces/Real"
DIG="dig 9.18.39"

gen() {
  local name=$1; shift
  if [ "$MODE" = eval ]; then
    python3 -I "$PKG/tools/dns_to_lean.py" eval "$OUT/Eval$name.lean" "DnsTrace.Traces.Real.$name" "$@"
  else
    python3 -I "$PKG/tools/dns_to_lean.py" emit "$PKG/DnsTrace/Traces/Real/$name.lean" \
      "DnsTrace.Traces.Real.$name" "$OUT/verdicts-$name.txt" "$@"
  fi
}

resolver() {
  local name=$1 file=$2 prefix=$3 server=$4 last=$5
  gen ${name}1 "$J/$file:1:34:$prefix:$DIG:$server"
  gen ${name}2 "$J/$file:35:68:$prefix:$DIG:$server"
  gen ${name}3 "$J/$file:69:102:$prefix:$DIG:$server"
  gen ${name}4 "$J/$file:103:$last:$prefix:$DIG:$server"
}

resolver Cloudflare cloudflare.jsonl rcf "Cloudflare 1.1.1.1" 136
resolver Google google.jsonl rgg "Google 8.8.8.8" 136
resolver Quad9 quad9.jsonl rq9 "Quad9 9.9.9.9" 137
gen RootTld "$J/root-a.jsonl:1:9:rootA:$DIG:a.root-servers.net 198.41.0.4" \
  "$J/root-k.jsonl:1:9:rootK:$DIG:k.root-servers.net 193.0.14.129" \
  "$J/tld-com.jsonl:1:5:tldCom:$DIG:a.gtld-servers.net 192.5.6.30 (com)" \
  "$J/tld-org.jsonl:1:7:tldOrg:$DIG:an org name server 199.19.56.1"
gen Authoritative "$J/auth-google.jsonl:1:7:authGoogle:$DIG:ns1.google.com 216.239.32.10" \
  "$J/auth-example.jsonl:1:7:authExample:$DIG:an example.com name server 108.162.195.228" \
  "$J/auth-cloudflare.jsonl:1:7:authCf:$DIG:a cloudflare.com name server 162.159.0.33" \
  "$J/auth-wikipedia.jsonl:1:7:authWiki:$DIG:a wikipedia.org name server 208.80.154.238" \
  "$J/auth-akamai.jsonl:1:7:authAkamai:$DIG:an akamai.com name server 193.108.91.66" \
  "$J/auth-amazon.jsonl:1:7:authAmazon:$DIG:an amazon.com name server 205.251.197.167"
gen Iterative "$J/trace.jsonl:1:12:iter:$DIG +trace:root, TLD and authoritative servers"
