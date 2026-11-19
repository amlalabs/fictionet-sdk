#!/bin/bash
# curl runs against public HTTP/2 servers through h2tap (tls). The captures of
# 2026-11-18 (cloudflare, google, nghttp2, github) came from an earlier form of
# this script; those of 2026-11-19 from h2_sites_20261119.txt. Each host gets
# its own h2tap on 127.0.0.1, started here and stopped by its PID when the
# host's runs are done; curl is pointed at it with --connect-to and skips
# verification of the relay's throwaway certificate (-k). The relay verifies
# the real server.
#
# Usage: h2_capture_tls.sh OUT SITES
#   SITES has one run (one connection) per line: NAME HOST CURL-ARGS...
#   Lines with the same NAME are that capture's runs 1, 2, ... in order:
#   curl's trace log for run N goes to OUT/curl-NAME-NN.log and h2tap
#   appends the connection's octets to OUT/NAME.jsonl as line N. All runs
#   for one NAME must use one HOST and sit on consecutive lines.
#   In CURL-ARGS, @HEADERS40 stands for 40 request fields
#   (x-fictionet-trace-01 ... -40, 100-octet values: more than the 4096-octet
#   HPACK table holds), @HEADERS200 for 200 such fields (a field block of
#   about 16200 octets, just inside one HEADERS frame), @HEADERS300 for 300
#   (a field block over 16384 octets, so curl sends HEADERS and CONTINUATION
#   frames), and @BODY100K for a 100000-octet request body.
# Environment: H2TAP (the h2tap binary), CURL (curl 8.22.0 with nghttp2
# 1.70.0, the version tools/h2_to_lean.py reads the trace log of).
set -uf
OUT=$1
SITES=$2
H2TAP=${H2TAP:-h2tap}
CURL=${CURL:-curl}
C="$CURL -sk -o /dev/null --http2 -v --trace-config all"
mkdir -p "$OUT"
BODY=$OUT/body100k
head -c 100000 /dev/zero | tr '\0' x > "$BODY"
HEADERS40=()
HEADERS200=()
HEADERS300=()
for i in $(seq 1 300); do
  field=(-H "$(printf "x-fictionet-trace-%02d: %0100d" "$i" "$i")")
  [ "$i" -gt 40 ] || HEADERS40+=("${field[@]}")
  [ "$i" -gt 200 ] || HEADERS200+=("${field[@]}")
  HEADERS300+=("${field[@]}")
done

port=15400
cur=""
tap_pid=""
n=0
stop_tap() {
  if [ -n "$tap_pid" ]; then
    sleep 2
    kill "$tap_pid"
    wait "$tap_pid" 2> /dev/null
    tap_pid=""
  fi
}
while read -r name host rest; do
  case "$name" in "" | "#"*) continue ;; esac
  if [ "$name" != "$cur" ]; then
    stop_tap
    port=$((port + 1))
    "$H2TAP" tls $port "$host:443" "$OUT/$name.jsonl" &
    tap_pid=$!
    sleep 0.5
    cur=$name
    n=0
  fi
  n=$((n + 1))
  args=()
  for a in $rest; do
    case "$a" in
      @HEADERS40) args+=("${HEADERS40[@]}") ;;
      @HEADERS200) args+=("${HEADERS200[@]}") ;;
      @HEADERS300) args+=("${HEADERS300[@]}") ;;
      @BODY100K) args+=(--data-binary "@$BODY") ;;
      *) args+=("$a") ;;
    esac
  done
  $C -m 60 --connect-to "$host:443:127.0.0.1:$port" "${args[@]}" \
    > /dev/null 2> "$(printf "%s/curl-%s-%02d.log" "$OUT" "$name" $n)"
  echo "$name run $n: curl exit $?"
  sleep 1
done < "$SITES"
stop_tap
