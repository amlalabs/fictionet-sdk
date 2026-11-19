#!/bin/bash
# Capture real DNS exchanges with public servers: one pcap per peer, taken
# with tcpdump on the host's interface while dns_queries_real.sh queries it.
# Usage: dns_capture_real.sh OUTDIR   (needs sudo for tcpdump and ethtool)
#
# The interface's transmit checksum offload is turned off for the capture
# and restored after it: with offload on, tcpdump sees outgoing UDP and TCP
# segments before the NIC fills in the checksum, so their checksum fields
# are not the octets on the wire.
set -u
OUT=$1
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$OUT"
IF=$(ip route show default | awk '{print $5; exit}')
OFFLOAD=$(ethtool -k "$IF" | awk '/^tx-checksumming:/ {print $2}')
TCPDUMP_PID=
restore() {
  [ -n "$TCPDUMP_PID" ] && sudo kill "$TCPDUMP_PID" 2>/dev/null
  [ "$OFFLOAD" = on ] && sudo ethtool -K "$IF" tx on
}
trap restore EXIT
[ "$OFFLOAD" = on ] && sudo ethtool -K "$IF" tx off
ethtool -k "$IF" | grep '^tx-checksumming' > "$OUT/offload.txt"
dig -v > "$OUT/dig-version.txt" 2>&1

# Start tcpdump with FILTER into OUT/NAME.pcap and wait until it listens.
start() {
  local name=$1 filter=$2
  sudo tcpdump -i "$IF" -s 0 -U -n -w "$OUT/$name.pcap" "$filter" 2> "$OUT/$name.tcpdump.log" &
  TCPDUMP_PID=$!
  for _ in $(seq 50); do
    grep -q 'listening on' "$OUT/$name.tcpdump.log" && break
    sleep 0.1
  done
}
stop() {
  sleep 1
  sudo kill "$TCPDUMP_PID"
  wait "$TCPDUMP_PID" 2>/dev/null
  TCPDUMP_PID=
}
peer() {
  local name=$1 set=$2 addr=$3
  echo "$name $set $addr" >> "$OUT/peers.txt"
  start "$name" "host $addr and port 53"
  bash "$HERE/dns_queries_real.sh" "$set" "$addr"
  stop
}
# The first IPv4 address of NAME, looked up before any capture starts.
addr() { dig -4 +short @1.1.1.1 "$1" A | grep -E '^[0-9.]+$' | head -1; }

: > "$OUT/peers.txt"
GOOGLE_NS=$(addr ns1.google.com)
IANA_NS=$(addr "$(dig +short @1.1.1.1 example.com NS | sort | head -1)")
CF_NS=$(addr "$(dig +short @1.1.1.1 cloudflare.com NS | sort | head -1)")
WIKI_NS=$(addr "$(dig +short @1.1.1.1 wikipedia.org NS | sort | head -1)")
AKAMAI_NS=$(addr "$(dig +short @1.1.1.1 akamai.com NS | sort | head -1)")
AMAZON_NS=$(addr "$(dig +short @1.1.1.1 amazon.com NS | sort | head -1)")
ORG_NS=$(addr "$(dig +short @1.1.1.1 org NS | sort | head -1)")

peer cloudflare resolver 1.1.1.1
peer google resolver 8.8.8.8
peer quad9 resolver 9.9.9.9
peer root-a root 198.41.0.4
peer root-k root 193.0.14.129
peer tld-com tld 192.5.6.30
peer tld-org auth:org "$ORG_NS"
peer auth-google auth:google.com "$GOOGLE_NS"
peer auth-example auth:example.com "$IANA_NS"
peer auth-cloudflare auth:cloudflare.com "$CF_NS"
peer auth-wikipedia auth:wikipedia.org "$WIKI_NS"
peer auth-akamai auth:akamai.com "$AKAMAI_NS"
peer auth-amazon auth:amazon.com "$AMAZON_NS"

# Iterative resolution from the root (dig +trace), all port 53 traffic
# except the VPC resolver the host's own stub uses.
VPC=$(awk '/^nameserver/ && $2 != "127.0.0.53" {print $2; exit}' /run/systemd/resolve/resolv.conf)
echo "trace iterative ${VPC:-none}" >> "$OUT/peers.txt"
start trace "port 53${VPC:+ and not host $VPC}"
for n in www.ietf.org www.wikipedia.org www.cloudflare.com; do
  dig -4 @1.1.1.1 +trace +dnssec +tries=1 +time=4 "$n" A > /dev/null
  sleep 0.2
done
stop
ls -l "$OUT"
