"""A recording DNS relay for trace checking.

Listens on 127.0.0.1:PORT for UDP and TCP, forwards every query unchanged to
UPSTREAM (host:port), relays the reply unchanged, and appends one JSON line
per exchange to LOG: the transport, the upstream, and the exact octets in
each direction (for TCP, the whole byte stream each way, framing included).

Usage: python3 -I dns_relay.py PORT UPSTREAM_HOST UPSTREAM_PORT LOG
"""

import json
import socket
import sys
import threading
import time

port = int(sys.argv[1])
upstream = (sys.argv[2], int(sys.argv[3]))
log_path = sys.argv[4]
lock = threading.Lock()


def record(entry):
    with lock:
        with open(log_path, "a") as f:
            f.write(json.dumps(entry) + "\n")


def serve_udp():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.bind(("127.0.0.1", port))
    while True:
        query, client = s.recvfrom(65535)
        threading.Thread(target=udp_exchange, args=(s, query, client), daemon=True).start()


def udp_exchange(s, query, client):
    u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    u.settimeout(5)
    u.sendto(query, upstream)
    try:
        reply, _ = u.recvfrom(65535)
    except socket.timeout:
        record({"transport": "udp", "upstream": "%s:%d" % upstream, "query": query.hex(),
                "response": None, "time": time.time()})
        return
    s.sendto(reply, client)
    record({"transport": "udp", "upstream": "%s:%d" % upstream, "query": query.hex(),
            "response": reply.hex(), "time": time.time()})


def pump(src, dst, buf, done):
    try:
        while True:
            data = src.recv(65535)
            if not data:
                break
            buf.extend(data)
            dst.sendall(data)
    except OSError:
        pass
    try:
        dst.shutdown(socket.SHUT_WR)
    except OSError:
        pass
    done.set()


def tcp_exchange(conn):
    up = socket.create_connection(upstream, timeout=10)
    c2s, s2c = bytearray(), bytearray()
    d1, d2 = threading.Event(), threading.Event()
    threading.Thread(target=pump, args=(conn, up, c2s, d1), daemon=True).start()
    threading.Thread(target=pump, args=(up, conn, s2c, d2), daemon=True).start()
    d1.wait(30)
    d2.wait(30)
    conn.close()
    up.close()
    record({"transport": "tcp", "upstream": "%s:%d" % upstream, "query": bytes(c2s).hex(),
            "response": bytes(s2c).hex(), "time": time.time()})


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
