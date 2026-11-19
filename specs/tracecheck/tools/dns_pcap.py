"""Turn a tcpdump capture of DNS traffic into the JSON lines the DNS and UDP
trace converters read.

The capture is a classic pcap file (tcpdump -w, Ethernet link type) taken on
the host that sent the queries (dns_capture_real.sh). Writes two files:

  DNS_OUT: one JSON line per DNS exchange, in the format dns_relay.py writes
    and dns_to_lean.py reads. UDP: the query and the first datagram that
    came back to the query's socket ("response", null if none), every such
    datagram under "replies", and the four endpoints as the IP and UDP
    headers show them. TCP: one line per connection, "events" holding each
    segment's new payload octets in capture order ("c2s" from the host that
    opened the connection), after reassembly by sequence number.

  UDP_OUT: one JSON line per UDP datagram (IPv4 only): the IP source and
    destination addresses, "payload", the octets of the IP payload exactly
    as the IP Total Length delimits them (Ethernet padding is not part of
    it), and "dir", "out" when the source is the capturing host. Datagrams
    split into IP fragments are reassembled first and marked "fragments".

Usage: python3 -I dns_pcap.py PCAP HOST_ADDR DNS_OUT UDP_OUT
HOST_ADDR is the capturing host's IPv4 address (the query side).
"""

import json
import socket
import struct
import sys


def packets(path):
    with open(path, "rb") as f:
        data = f.read()
    magic = data[:4]
    if magic == b"\xd4\xc3\xb2\xa1":
        e, scale = "<", 1e-6
    elif magic == b"\xa1\xb2\xc3\xd4":
        e, scale = ">", 1e-6
    elif magic == b"\x4d\x3c\xb2\xa1":
        e, scale = "<", 1e-9
    elif magic == b"\xa1\xb2\x3c\x4d":
        e, scale = ">", 1e-9
    else:
        raise ValueError("not a classic pcap file")
    linktype = struct.unpack(e + "I", data[20:24])[0]
    if linktype != 1:
        raise ValueError("link type %d, expected Ethernet (1)" % linktype)
    p = 24
    while p + 16 <= len(data):
        sec, frac, incl, orig = struct.unpack(e + "IIII", data[p:p + 16])
        frame = data[p + 16:p + 16 + incl]
        if incl != orig:
            raise ValueError("frame cut short by the snap length")
        p += 16 + incl
        yield sec + frac * scale, frame


def ipv4_datagrams(path):
    """(time, src, dst, proto, payload, fragmented) for each IPv4 datagram,
    reassembling fragments (RFC 791 3.2)."""
    pending = {}
    for t, frame in packets(path):
        etype = frame[12] << 8 | frame[13]
        off = 14
        if etype == 0x8100:
            etype = frame[16] << 8 | frame[17]
            off = 18
        if etype != 0x0800:
            continue
        ip = frame[off:]
        ihl = (ip[0] & 15) * 4
        total = ip[2] << 8 | ip[3]
        if ip[0] >> 4 != 4 or total > len(ip) or ihl < 20:
            raise ValueError("malformed IPv4 header at %f" % t)
        ident = ip[4] << 8 | ip[5]
        flags_frag = ip[6] << 8 | ip[7]
        more, frag_off = bool(flags_frag & 0x2000), (flags_frag & 0x1fff) * 8
        src, dst, proto = socket.inet_ntoa(ip[12:16]), socket.inet_ntoa(ip[16:20]), ip[9]
        payload = ip[ihl:total]
        if not more and frag_off == 0:
            yield t, src, dst, proto, payload, False
            continue
        key = (src, dst, proto, ident)
        entry = pending.setdefault(key, {"parts": {}, "end": None, "time": t})
        entry["parts"][frag_off] = payload
        if not more:
            entry["end"] = frag_off + len(payload)
        if entry["end"] is not None:
            buf, pos = b"", 0
            for o in sorted(entry["parts"]):
                if o != pos:
                    break
                buf += entry["parts"][o]
                pos = o + len(entry["parts"][o])
            if pos == entry["end"]:
                del pending[key]
                yield entry["time"], src, dst, proto, buf, True


def main():
    pcap, host, dns_out, udp_out = sys.argv[1:5]
    udp_lines, exchanges = [], []
    open_udp = {}   # (client ep, server ep) -> exchange awaiting datagrams
    conns = {}      # (client ep, server ep) -> TCP connection state
    for t, src, dst, proto, payload, fragmented in ipv4_datagrams(pcap):
        if proto == 17:
            d = {"time": t, "src": src, "dst": dst, "payload": payload.hex(),
                 "dir": "out" if src == host else "in"}
            if fragmented:
                d["fragments"] = True
            udp_lines.append(d)
            if len(payload) < 8:
                continue
            sport, dport, length = struct.unpack(">HHH", payload[:6])
            data = payload[8:length]
            a, b = [src, sport], [dst, dport]
            if src == host and dport == 53:
                e = {"transport": "udp", "start": t, "upstream": "%s:%d" % tuple(b),
                     "query": data.hex(), "query_src": a, "query_dst": b,
                     "response": None, "replies": []}
                exchanges.append(e)
                open_udp[(tuple(a), tuple(b))] = e
            elif dst == host and sport == 53:
                e = open_udp.get((tuple(b), tuple(a)))
                if e is None:
                    continue
                e["replies"].append({"octets": data.hex(), "src": a, "dst": b})
                if e["response"] is None:
                    e["response"] = data.hex()
                    e["reply_src"], e["reply_dst"] = a, b
        elif proto == 6:
            sport, dport, seq = struct.unpack(">HHI", payload[:8])
            flags = payload[13]
            off = (payload[12] >> 4) * 4
            data = payload[off:]
            a, b = (src, sport), (dst, dport)
            syn, fin, rst = flags & 2, flags & 1, flags & 4
            if syn and not flags & 16:
                c = {"transport": "tcp", "start": t, "upstream": "%s:%d" % b, "events": [],
                     "next": {"c2s": None, "s2c": None}, "held": {"c2s": {}, "s2c": {}}}
                conns[(a, b)] = c
                exchanges.append(c)
            if (a, b) in conns:
                c, d = conns[(a, b)], "c2s"
            elif (b, a) in conns:
                c, d = conns[(b, a)], "s2c"
            else:
                continue
            if syn:
                c["next"][d] = (seq + 1) & 0xffffffff
                continue
            if c["next"][d] is None or not data:
                continue
            c["held"][d][seq] = data
            # Deliver every held segment that continues the stream.
            new = b""
            progress = True
            while progress:
                progress = False
                for s in list(c["held"][d]):
                    seg = c["held"][d][s]
                    rel = (c["next"][d] - s) & 0xffffffff
                    if rel < len(seg):
                        new += seg[rel:]
                        c["next"][d] = (s + len(seg)) & 0xffffffff
                        del c["held"][d][s]
                        progress = True
                    elif (s - c["next"][d]) & 0xffffffff >= 0x80000000:
                        del c["held"][d][s]   # entirely old: a retransmission
            if new:
                c["events"].append([d, new.hex()])
    with open(dns_out, "w") as f:
        for e in sorted(exchanges, key=lambda e: e["start"]):
            if e["transport"] == "tcp":
                held = sum(len(h) for h in e["held"].values())
                e = {k: v for k, v in e.items() if k not in ("next", "held")}
                if held:
                    e["unreassembled_segments"] = held
            f.write(json.dumps(e) + "\n")
    with open(udp_out, "w") as f:
        for d in udp_lines:
            f.write(json.dumps(d) + "\n")
    print("%s: %d DNS exchanges (%d UDP, %d TCP), %d UDP datagrams" % (
        pcap, len(exchanges), sum(e["transport"] == "udp" for e in exchanges),
        sum(e["transport"] == "tcp" for e in exchanges), len(udp_lines)))


main()
