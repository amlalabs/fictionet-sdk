"""Print the header fields and the OPT record of captured DNS messages.

Usage: python3 -I dns_show.py PATH LINE [LINE...]   (JSON lines from dns_relay.py)
"""

import json
import sys


def skip_name(m, p):
    while True:
        n = m[p]
        if n == 0:
            return p + 1
        if n >= 192:
            return p + 2
        p += 1 + n


def show(m, label):
    if len(m) < 12:
        print(label, "short", m.hex())
        return
    b2, b3 = m[2], m[3]
    counts = [m[4 + 2 * i] << 8 | m[5 + 2 * i] for i in range(4)]
    print("%s id=%d qr=%d opcode=%d aa=%d tc=%d rd=%d ra=%d z=%d ad=%d cd=%d rcode=%d counts=%s len=%d" % (
        label, m[0] << 8 | m[1], b2 >> 7, (b2 >> 3) & 15, (b2 >> 2) & 1, (b2 >> 1) & 1, b2 & 1,
        b3 >> 7, (b3 >> 6) & 1, (b3 >> 5) & 1, (b3 >> 4) & 1, b3 & 15, counts, len(m)))
    p = 12
    for _ in range(counts[0]):
        p = skip_name(m, p) + 4
    for sec in range(1, 4):
        for _ in range(counts[sec]):
            start = p
            p = skip_name(m, p)
            t = m[p] << 8 | m[p + 1]
            cls = m[p + 2] << 8 | m[p + 3]
            ttl = int.from_bytes(m[p + 4:p + 8], "big")
            rdl = m[p + 8] << 8 | m[p + 9]
            if t == 41:
                print("   OPT payload=%d ext_rcode=%d version=%d do=%d z=%d rdata=%s" % (
                    cls, ttl >> 24, (ttl >> 16) & 255, (ttl >> 15) & 1, ttl & 0x7fff,
                    m[p + 10:p + 10 + rdl].hex()))
            else:
                print("   sec%d type=%d class=%d ttl=%d rdlen=%d owner@%d" % (sec, t, cls, ttl, rdl, start))
            p += 10 + rdl


path = sys.argv[1]
lines = open(path).read().splitlines()
for n in sys.argv[2:]:
    e = json.loads(lines[int(n) - 1])
    q, r = bytes.fromhex(e["query"]), bytes.fromhex(e["response"] or "")
    if e["transport"] == "tcp":
        q, r = q[2:], r[2:2 + (r[0] << 8 | r[1])] if len(r) > 2 else r
    show(q, "line %s %s query" % (n, e["transport"]))
    show(r, "line %s %s reply" % (n, e["transport"]))
