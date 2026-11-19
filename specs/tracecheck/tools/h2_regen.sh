#!/bin/bash
# Regenerate the HTTP/2 trace modules from the captures in $DATA/h2: evaluate
# each verdict, then write H2Trace/Traces/<Name>.lean stating it as a theorem.
# One module per connection keeps each kernel check's memory apart.
set -eu
DATA=/home/souvik/Projects/amlalabs/.fictionet-comp-work/tracecheck-data
PKG=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
source /home/souvik/Projects/amlalabs/.fictionet-comp-work/cand6j-env.sh
C=$DATA/h2
mkdir -p $PKG/H2Trace/Traces

gen() {
  local module=$1 capture=$2
  python3 -I $PKG/tools/h2_to_lean.py eval $C/Eval$module.lean H2Trace.Traces.$module "$capture"
  (cd $PKG && systemd-run --user --scope --quiet --slice=fictionet-lean.slice -p MemoryMax=20G \
    ~/.elan/bin/lake env lean $C/Eval$module.lean) > $C/verdicts-$module.txt
  python3 -I $PKG/tools/h2_to_lean.py emit $PKG/H2Trace/Traces/$module.lean H2Trace.Traces.$module \
    $C/verdicts-$module.txt "$capture"
}

CURL="curl 8.22.0 (nghttp2 1.70.0)"
GO="Go 1.27.1 net/http (local, h2c)"
docs=("GET /small." "GET /headers (20 response fields)." "GET /trailers (response trailers)."
  "GET /medium (20000-octet body)." "POST /echo with a form body."
  "GET /small, /headers, /small in turn on one connection."
  "GET /small, /headers, /trailers multiplexed (-Z)." "GET /small with repeated request fields.")
for i in $(seq 1 8); do
  n=$(printf "%02d" $i)
  gen Local$n "local$n:$C/local.jsonl:$i:$C/curl-local-$n.log:$CURL to $GO: ${docs[$((i - 1))]}"
done
gen Cloudflare01 "cloudflare01:$C/cloudflare.jsonl:1:$C/curl-cloudflare-01.log:$CURL to www.cloudflare.com: GET /cdn-cgi/trace."
# cloudflare.jsonl line 2 (two requests on one connection) is accepted by the
# compiled checker but its kernel check needs more than the 20 GB cap, so it
# has no theorem module.
gen Google01 "google01:$C/google.jsonl:1:$C/curl-google-01.log:$CURL to www.google.com: GET /robots.txt."
gen Nghttp2org01 "nghttp2org01:$C/nghttp2.jsonl:1:$C/curl-nghttp2-01.log:$CURL to nghttp2.org (nghttpx): GET /httpbin/get."
gen ApiGithub01 "apigithub01:$C/apigithub.jsonl:1:$C/curl-apigithub-01.log:$CURL to api.github.com: GET /zen."

# The 2026-11-19 captures from server 2 (tools/h2_sites_20261119.txt, run by
# h2_capture_tls.sh into $C/real): one module per run, named after the site
# and the run number (RealGoogle01 is www.google.com run 1).
R=$C/real
declare -A runs
while read -r name host rest; do
  case "$name" in "" | "#"*) continue ;; esac
  runs[$name]=$((${runs[$name]:-0} + 1))
  n=$(printf "%02d" ${runs[$name]})
  # whatsapp run 2: www.whatsapp.com set a per-client identifier cookie (wa_ul),
  # so that capture is not kept.
  [ "$name$n" != whatsapp02 ] || continue
  gen Real${name^}$n "$name$n:$R/$name.jsonl:${runs[$name]}:$R/curl-$name-$n.log:$CURL to $host: $rest."
done < $PKG/tools/h2_sites_20261119.txt

# Building all Real* modules at once needs more than aws-lake.sh's 22G default
# (six kernel checks of up to 300 KB captures): AWS_LAKE_MEM=120G lane-lake.sh.
