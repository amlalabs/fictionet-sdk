#!/bin/bash
# curl runs against public HTTP/2 servers through h2tap (tls). Each host has
# its own h2tap on 127.0.0.1; curl is pointed at it with --connect-to and
# skips verification of the relay's throwaway certificate (-k). The relay
# verifies the real server. curl's trace log for run N on HOST goes to
# $1/curl-NAME-NN.log.
set -u
OUT=$1
C="curl -sk -o /dev/null --http2 -v --trace-config all"
cap() {
  local name=$1 host=$2 port=$3 n=$4; shift 4
  $C --connect-to $host:443:127.0.0.1:$port "$@" 2> $(printf "%s/curl-%s-%02d.log" $OUT $name $n)
  sleep 1
}
cap cloudflare www.cloudflare.com 15382 2 https://www.cloudflare.com/cdn-cgi/trace https://www.cloudflare.com/cdn-cgi/trace
cap google www.google.com 15383 1 https://www.google.com/robots.txt
cap nghttp2 nghttp2.org 15384 1 https://nghttp2.org/httpbin/get
cap github github.com 15385 1 https://github.com/robots.txt
