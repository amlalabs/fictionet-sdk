#!/bin/bash
# Network namespace for tcp_capture.py --targets: a veth pair to the host,
# masqueraded out of the host's default route, with segmentation, receive
# coalescing and checksum offloads off on both ends so the tap inside sees the
# packets as they are on the wire. Needs root.
#   tcp_netns.sh up                  create namespace tcnet (device tcn0)
#   tcp_netns.sh netem '<in>' <p>   netem toward the namespace (in), and loss with
#                                    probability p of what it sends, dropped on the
#                                    host after the tap so its retransmissions show
#   tcp_netns.sh clear [<p>]         remove both
#   tcp_netns.sh down [<p>]          remove everything
set -euo pipefail

ns=tcnet
host_dev=tch0
ns_dev=tcn0
subnet=10.77.0.0/30

case "${1:-}" in
  up)
    uplink=$(ip -4 route show default | awk '{print $5; exit}')
    ip netns add "$ns"
    ip link add "$host_dev" type veth peer name "$ns_dev" netns "$ns"
    ip addr add 10.77.0.1/30 dev "$host_dev"
    ip link set "$host_dev" up
    ip -n "$ns" addr add 10.77.0.2/30 dev "$ns_dev"
    ip -n "$ns" link set lo up
    ip -n "$ns" link set "$ns_dev" up
    ip -n "$ns" route add default via 10.77.0.1
    ethtool -K "$host_dev" tso off gso off gro off tx off rx off >/dev/null
    ip netns exec "$ns" ethtool -K "$ns_dev" tso off gso off gro off tx off rx off >/dev/null
    sysctl -q -w net.ipv4.ip_forward=1
    iptables -t nat -A POSTROUTING -s "$subnet" -o "$uplink" -j MASQUERADE
    iptables -I FORWARD -i "$host_dev" -j ACCEPT
    iptables -I FORWARD -o "$host_dev" -j ACCEPT
    mkdir -p "/etc/netns/$ns"
    echo 'nameserver 1.1.1.1' > "/etc/netns/$ns/resolv.conf"
    ;;
  netem)
    tc qdisc replace dev "$host_dev" root netem $2
    iptables -I FORWARD -i "$host_dev" -m statistic --mode random --probability "$3" -j DROP
    ;;
  clear)
    tc qdisc del dev "$host_dev" root 2>/dev/null || true
    while iptables -D FORWARD -i "$host_dev" -m statistic --mode random --probability "${2:-0.03}" -j DROP 2>/dev/null; do :; done
    ;;
  down)
    tc qdisc del dev "$host_dev" root 2>/dev/null || true
    while iptables -D FORWARD -i "$host_dev" -m statistic --mode random --probability "${2:-0.03}" -j DROP 2>/dev/null; do :; done
    uplink=$(ip -4 route show default | awk '{print $5; exit}')
    iptables -t nat -D POSTROUTING -s "$subnet" -o "$uplink" -j MASQUERADE || true
    iptables -D FORWARD -i "$host_dev" -j ACCEPT || true
    iptables -D FORWARD -o "$host_dev" -j ACCEPT || true
    ip link del "$host_dev" 2>/dev/null || true
    ip netns del "$ns" 2>/dev/null || true
    rm -rf "/etc/netns/$ns"
    ;;
  *)
    echo 'usage: tcp_netns.sh up | netem <in> <p> | clear [<p>] | down' >&2
    exit 2
    ;;
esac
