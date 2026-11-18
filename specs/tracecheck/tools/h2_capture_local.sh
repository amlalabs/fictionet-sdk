#!/bin/bash
# curl runs against the local h2c server through h2tap (plain) on
# 127.0.0.1:$1. One connection per run; curl's trace log for run N goes to
# $2/curl-local-NN.log, and h2tap appends the octets as line N of its log.
set -u
P=$1
OUT=$2
U=http://127.0.0.1:$P
C="curl -s -o /dev/null --http2-prior-knowledge -v --trace-config all"
n=0
run() {
  n=$((n + 1))
  $C "$@" 2> $(printf "%s/curl-local-%02d.log" $OUT $n)
  sleep 0.3
}
run $U/small
run $U/headers
run $U/trailers
run $U/medium
run -d 'name=fictionet&kind=trace' $U/echo
run $U/small $U/headers $U/small
run -Z --parallel-max 3 $U/small $U/headers $U/trailers
run -H 'X-Custom: one' -H 'X-Custom: two' -H 'Cookie: a=1' -H 'Cookie: b=2' $U/small
