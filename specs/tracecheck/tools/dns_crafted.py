"""Crafted DNS traffic for the rules dig never exercises, sent through a
recording relay (dns_relay.py) on 127.0.0.1:PORT whose upstream is the local
authoritative server (zone tc.test). Each case is one UDP exchange or one
TCP connection; this program is the requestor, written to the rule tested:

  tcp-sequential-reuse   ID 7 for a query, its reply, then ID 7 again
                         (RFC 7766 6.2.1 allows it: the first is no longer
                         in flight)
  tcp-overlapping-reuse  two queries with ID 9 before either reply
                         (RFC 7766 6.2.1 forbids it)
  tcp-pipelined          three queries with IDs 1, 2, 3 back to back; the
                         server may answer in any order (RFC 7766 7)
  tcp-incomplete         a length prefix and part of a message, then close
  udp-short              a 5-octet UDP datagram (no complete header)

Usage: python3 -I dns_crafted.py PORT
"""

import socket
import struct
import sys
import time

port = int(sys.argv[1])


def query(qid, name, qtype=1):
    header = struct.pack(">HHHHHH", qid, 0x0100, 1, 0, 0, 0)
    qname = b"".join(bytes([len(l)]) + l.encode() for l in name.split(".")) + b"\x00"
    return header + qname + struct.pack(">HH", qtype, 1)


def framed(m):
    return struct.pack(">H", len(m)) + m


def read_reply(s):
    head = b""
    while len(head) < 2:
        head += s.recv(2 - len(head))
    n = struct.unpack(">H", head)[0]
    body = b""
    while len(body) < n:
        body += s.recv(n - len(body))
    return body


def connect():
    return socket.create_connection(("127.0.0.1", port), timeout=5)


def sequential_reuse():
    s = connect()
    s.sendall(framed(query(7, "www.tc.test")))
    read_reply(s)
    s.sendall(framed(query(7, "web.tc.test")))
    read_reply(s)
    s.close()


def overlapping_reuse():
    s = connect()
    s.sendall(framed(query(9, "www.tc.test")) + framed(query(9, "web.tc.test")))
    for _ in range(2):
        try:
            read_reply(s)
        except OSError:
            break
    s.close()


def pipelined():
    s = connect()
    s.sendall(framed(query(1, "big.tc.test", 16)) + framed(query(2, "www.tc.test")) +
              framed(query(3, "mail.tc.test", 28)))
    for _ in range(3):
        read_reply(s)
    s.close()


def incomplete():
    s = connect()
    m = framed(query(11, "www.tc.test"))
    s.sendall(m[:10])
    time.sleep(0.5)
    s.close()


def udp_short():
    u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    u.settimeout(6)
    u.sendto(b"\x12\x34\x01\x00\x00", ("127.0.0.1", port))
    try:
        u.recvfrom(65535)
    except socket.timeout:
        pass


for case in (sequential_reuse, overlapping_reuse, pipelined, incomplete, udp_short):
    case()
    time.sleep(0.5)
