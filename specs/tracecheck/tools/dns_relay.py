"""A recording DNS relay for trace checking.

Listens on 127.0.0.1:PORT for UDP and TCP, forwards every query unchanged to
UPSTREAM (host:port), relays the reply unchanged, and appends one JSON line
per exchange to LOG, with "start", the time the query (or connection)
arrived; lines are written when an exchange ends, so order by "start".

UDP: the query and reply octets ("response" is null when no reply came
within 5 seconds, "error" says why), and the four endpoints of the upstream
exchange as the relay's socket saw them: the query's source (the relay's
address, chosen by routing and set with IP_PKTINFO) and destination (the
upstream), and the reply's actual source (from recvfrom) and destination
(from IP_PKTINFO). Every datagram that arrives on the socket within the
wait is recorded under "replies"; the first is "response".

TCP: "events", the octets of each read in either direction, in the order
the relay forwarded them ("c2s" from the client, "s2c" from the server).

Usage: python3 -I dns_relay.py PORT UPSTREAM_HOST UPSTREAM_PORT LOG
"""

import json
import socket
import struct
import sys
import threading
import time

port = int(sys.argv[1])
upstream = (sys.argv[2], int(sys.argv[3]))
log_path = sys.argv[4]
lock = threading.Lock()


def record(entry):
    entry["time"] = time.time()
    with lock:
        with open(log_path, "a") as f:
            f.write(json.dumps(entry) + "\n")


def source_address(dst):
    probe = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    probe.connect(dst)
    addr = probe.getsockname()[0]
    probe.close()
    return addr


def serve_udp():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.bind(("127.0.0.1", port))
    while True:
        query, client = s.recvfrom(65535)
        threading.Thread(target=udp_exchange, args=(s, query, client), daemon=True).start()


def udp_exchange(s, query, client):
    start = time.time()
    u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    u.setsockopt(socket.IPPROTO_IP, socket.IP_PKTINFO, 1)
    u.bind(("0.0.0.0", 0))
    src = source_address(upstream)
    pktinfo = struct.pack("@I4s4s", 0, socket.inet_aton(src), socket.inet_aton("0.0.0.0"))
    u.sendmsg([query], [(socket.IPPROTO_IP, socket.IP_PKTINFO, pktinfo)], 0, upstream)
    entry = {"transport": "udp", "start": start, "upstream": "%s:%d" % upstream, "query": query.hex(),
             "query_src": [src, u.getsockname()[1]], "query_dst": list(upstream),
             "response": None, "replies": []}
    deadline = time.time() + 5
    while True:
        u.settimeout(max(0.01, deadline - time.time()))
        try:
            data, anc, _, sender = u.recvmsg(65535, 256)
        except socket.timeout:
            if entry["response"] is None:
                entry["error"] = "timeout"
            break
        except OSError as e:
            entry["error"] = type(e).__name__
            break
        dst = None
        for level, kind, value in anc:
            if level == socket.IPPROTO_IP and kind == socket.IP_PKTINFO:
                dst = socket.inet_ntoa(value[8:12])
        reply = {"octets": data.hex(), "src": [sender[0], sender[1]],
                 "dst": [dst, u.getsockname()[1]]}
        entry["replies"].append(reply)
        if entry["response"] is None:
            entry["response"] = data.hex()
            entry["reply_src"], entry["reply_dst"] = reply["src"], reply["dst"]
            s.sendto(data, client)
            # Keep listening briefly for further datagrams on this socket.
            deadline = min(deadline, time.time() + 0.5)
    record(entry)


def pump(src, dst, direction, events, done):
    try:
        while True:
            data = src.recv(65535)
            if not data:
                break
            with lock:
                events.append([direction, data.hex()])
                dst.sendall(data)
    except OSError:
        pass
    try:
        dst.shutdown(socket.SHUT_WR)
    except OSError:
        pass
    done.set()


def tcp_exchange(conn):
    start = time.time()
    up = socket.create_connection(upstream, timeout=10)
    events = []
    d1, d2 = threading.Event(), threading.Event()
    threading.Thread(target=pump, args=(conn, up, "c2s", events, d1), daemon=True).start()
    threading.Thread(target=pump, args=(up, conn, "s2c", events, d2), daemon=True).start()
    d1.wait(30)
    d2.wait(30)
    conn.close()
    up.close()
    record({"transport": "tcp", "start": start, "upstream": "%s:%d" % upstream, "events": events})


def serve_tcp():
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    s.bind(("127.0.0.1", port))
    s.listen(16)
    while True:
        conn, _ = s.accept()
        threading.Thread(target=tcp_exchange, args=(conn,), daemon=True).start()


threading.Thread(target=serve_tcp, daemon=True).start()
serve_udp()
