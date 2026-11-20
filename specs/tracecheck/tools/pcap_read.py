"""Read classic pcap files (Ethernet link type) and reassemble TCP streams.

Shared by ssh_to_lean.py and dhcp_to_lean.py. Standard library only.
"""

import struct


def frames(path):
    """Yield (timestamp, frame bytes) for each record of an Ethernet pcap."""
    data = open(path, "rb").read()
    magic = data[:4]
    if magic in (b"\xd4\xc3\xb2\xa1", b"\x4d\x3c\xb2\xa1"):
        endian = "<"
    elif magic in (b"\xa1\xb2\xc3\xd4", b"\xa1\xb2\x3c\x4d"):
        endian = ">"
    else:
        raise ValueError(f"{path}: not a pcap file")
    nano = magic in (b"\x4d\x3c\xb2\xa1", b"\xa1\xb2\x3c\x4d")
    linktype = struct.unpack(endian + "I", data[20:24])[0]
    if linktype != 1:
        raise ValueError(f"{path}: link type {linktype}, expected Ethernet")
    pos = 24
    while pos + 16 <= len(data):
        sec, frac, incl, _orig = struct.unpack(endian + "IIII", data[pos:pos + 16])
        pos += 16
        yield sec + frac / (1e9 if nano else 1e6), data[pos:pos + incl]
        pos += incl


def ip_packet(frame):
    """(ethernet dst, ethernet src, IP version, IP header bytes, IP payload) or None."""
    dst, src = frame[0:6], frame[6:12]
    ethertype = struct.unpack(">H", frame[12:14])[0]
    off = 14
    while ethertype == 0x8100:
        ethertype = struct.unpack(">H", frame[off + 2:off + 4])[0]
        off += 4
    if ethertype == 0x0800:
        ihl = (frame[off] & 15) * 4
        total = struct.unpack(">H", frame[off + 2:off + 4])[0]
        return dst, src, 4, frame[off:off + ihl], frame[off + ihl:off + total]
    if ethertype == 0x86DD:
        plen = struct.unpack(">H", frame[off + 4:off + 6])[0]
        if frame[off + 6] != 6:
            return None  # extension headers do not occur in these captures
        return dst, src, 6, frame[off:off + 40], frame[off + 40:off + 40 + plen]
    return None


def addresses(version, header):
    if version == 4:
        return header[12:16], header[16:20], header[9]
    return header[8:24], header[24:40], header[6]


def tcp_streams(path):
    """The two byte streams of the single TCP connection in a capture.

    Returns (client, server), each a list of (stream offset, bytes, time) in
    arrival order, and the reassembled byte strings with, for every byte, the
    time it first arrived. The client is the side that sent the first SYN.
    Retransmitted bytes must equal the bytes first seen at that offset.
    """
    segs = []
    for ts, frame in frames(path):
        p = ip_packet(frame)
        if p is None:
            continue
        _, _, version, header, body = p
        src, dst, proto = addresses(version, header)
        if proto != 6:
            continue
        sport, dport, seq = struct.unpack(">HHI", body[:8])
        flags = body[13]
        doff = (body[12] >> 4) * 4
        segs.append((ts, (src, sport), (dst, dport), seq, flags, body[doff:]))
    syn = next(s for s in segs if s[4] & 0x02 and not s[4] & 0x10)
    client_ep, server_ep = syn[1], syn[2]
    isn = {client_ep: syn[3]}
    synack = next(s for s in segs if s[1] == server_ep and s[4] & 0x12 == 0x12)
    isn[server_ep] = synack[3]
    out = {}
    for ep in (client_ep, server_ep):
        buf = bytearray()
        times = []
        for ts, src, dst, seq, flags, payload in segs:
            if src != ep or not payload:
                continue
            off = (seq - isn[ep] - 1) % (1 << 32)
            if off > len(buf):
                raise ValueError(f"{path}: gap in the stream at {len(buf)} (segment at {off})")
            overlap = buf[off:off + len(payload)]
            if bytes(overlap) != payload[:len(overlap)]:
                raise ValueError(f"{path}: retransmission differs at offset {off}")
            new = payload[len(overlap):]
            buf += new
            times += [ts] * len(new)
        out[ep] = (bytes(buf), times)
    return out[client_ep], out[server_ep]
