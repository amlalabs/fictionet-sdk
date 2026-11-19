#!/usr/bin/env python3
"""Remove QUIC packet protection from a quic_capture_net.py connection.

Reads `capture.pcap` (Ethernet, IPv4, UDP) and `session.keys` (the client's
SSLKEYLOGFILE) in a connection directory and writes `packets.json` in the
format of quic_capture.py, which quic_to_lean.py reads:

  packets        every QUIC version 1 or 2 packet the client's keys open: the
                 header with protection removed, the decoded packet number and
                 the plaintext payload, in wire order (RFC 9001 sections 5.3-5.4)
  unprotected    Version Negotiation and Retry packets, long headers of other
                 versions, and bytes after a packet that are no QUIC packet,
                 as their wire bytes
  undecryptable  packets no key opens, with the reason; nothing is left out

Keys follow RFC 9001 section 5 for version 1 and RFC 9369 section 3.3 for
version 2 (servers that use compatible version negotiation, RFC 9368).
"""

import argparse
import hashlib
import hmac
import json
from pathlib import Path
import struct

from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, ChaCha20Poly1305
from cryptography.exceptions import InvalidTag

V1, V2 = 0x00000001, 0x6B3343CF
# RFC 9001 section 5.2 and RFC 9369 section 3.3.1.
INITIAL_SALT = {V1: bytes.fromhex("38762cf7f55934b34d179ae6a4c80cadccbb7f0a"),
                V2: bytes.fromhex("0dede3def700a6db819381be6e269dcbf9bd2ed9")}
# RFC 9369 section 3.3.2: the labels of version 2.
LABEL_PREFIX = {V1: b"quic ", V2: b"quicv2 "}
# RFC 9000 section 17.2 and RFC 9369 section 3.2: long header packet types.
LONG_TYPES = {V1: {0: "initial", 1: "zero_rtt", 2: "handshake", 3: "retry"},
              V2: {1: "initial", 2: "zero_rtt", 3: "handshake", 0: "retry"}}
RETRY_TAG_LEN = 16
SUITES = {
    0x1301: ("sha256", AESGCM, 16, "aes"),
    0x1302: ("sha384", AESGCM, 32, "aes"),
    0x1303: ("sha256", ChaCha20Poly1305, 32, "chacha"),
}


def hkdf_extract(name, salt, ikm):
    return hmac.digest(salt, ikm, name)


def expand_label(name, secret, label, length):
    full = b"tls13 " + label
    info = length.to_bytes(2, "big") + bytes([len(full)]) + full + b"\x00"
    out, block, counter = b"", b"", 1
    while len(out) < length:
        block = hmac.digest(secret, block + info + bytes([counter]), name)
        out += block
        counter += 1
    return out[:length]


class Keys:
    def __init__(self, suite, secret, version):
        self.suite, self.version = suite, version
        name, aead, key_len, hp = SUITES[suite]
        prefix = LABEL_PREFIX[version]
        self.name, self.secret = name, secret
        self.aead = aead(expand_label(name, secret, prefix + b"key", key_len))
        self.iv = expand_label(name, secret, prefix + b"iv", 12)
        self.hp_key = expand_label(name, secret, prefix + b"hp", key_len)
        self.hp = hp

    def next(self):
        nxt = Keys(self.suite, expand_label(self.name, self.secret, LABEL_PREFIX[self.version] + b"ku",
                                            hashlib.new(self.name).digest_size), self.version)
        nxt.hp_key = self.hp_key  # RFC 9001 section 6: the header protection key is not updated
        return nxt

    def mask(self, sample):
        if self.hp == "aes":
            enc = Cipher(algorithms.AES(self.hp_key), modes.ECB()).encryptor()
            return enc.update(sample) + enc.finalize()
        enc = Cipher(algorithms.ChaCha20(self.hp_key, sample), mode=None).encryptor()
        return enc.update(b"\x00" * 5)

    def open(self, pn, header, ciphertext):
        nonce = (int.from_bytes(self.iv, "big") ^ pn).to_bytes(12, "big")
        return self.aead.decrypt(nonce, ciphertext, header)


def initial_keys(dcid, version):
    secret = hkdf_extract("sha256", INITIAL_SALT[version], dcid)
    return {False: Keys(0x1301, expand_label("sha256", secret, b"client in", 32), version),
            True: Keys(0x1301, expand_label("sha256", secret, b"server in", 32), version)}


# RFC 9001 section 5.8 and RFC 9369 section 3.3.3.
RETRY_KEY = {V1: (bytes.fromhex("be0c690b9f66575a1d766b54e368c84e"), bytes.fromhex("461599d35d632bf2239825bb")),
             V2: (bytes.fromhex("8fb4b01b56ac48e260fbcbcead7ccc92"), bytes.fromhex("d86969bc2d7c6d9990efb04a"))}


def retry_tag_valid(packet, odcid):
    """RFC 9001 section 5.8: the tag is AES-128-GCM over the Retry Pseudo-Packet."""
    version = int.from_bytes(packet[1:5], "big")
    key, nonce = RETRY_KEY[version]
    pseudo = bytes([len(odcid)]) + odcid + packet[:-RETRY_TAG_LEN]
    return AESGCM(key).encrypt(nonce, b"", pseudo) == packet[-RETRY_TAG_LEN:]


def read_keylog(path):
    secrets = {}
    for line in path.read_text(encoding="ascii").splitlines():
        if not line or line.startswith("#"):
            continue
        label, random, secret = line.split()
        secrets.setdefault(random, {})[label] = bytes.fromhex(secret)
    return secrets


def client_hello_random(payload):
    """The ClientHello random (RFC 8446 4.1.2) at CRYPTO offset 0 of a client Initial."""
    hello = crypto_frames(payload).get(0)
    if not hello or hello[0] != 1 or len(hello) < 38:
        return None
    return hello[6:38].hex()


def pcap_udp(path, server, port):
    data = path.read_bytes()
    magic = struct.unpack("<I", data[:4])[0]
    if magic not in (0xA1B2C3D4, 0xA1B23C4D):
        raise ValueError("not a little-endian pcap file")
    nano = magic == 0xA1B23C4D
    if struct.unpack("<I", data[20:24])[0] != 1:
        raise ValueError("pcap link type is not Ethernet")
    pos = 24
    while pos < len(data):
        sec, frac, incl, orig = struct.unpack("<IIII", data[pos:pos + 16])
        frame = data[pos + 16:pos + 16 + incl]
        pos += 16 + incl
        if incl != orig:
            raise ValueError("truncated frame in pcap")
        if frame[12:14] != b"\x08\x00":
            continue
        ip = frame[14:]
        ihl = (ip[0] & 15) * 4
        if ip[9] != 17:
            continue
        flags = int.from_bytes(ip[6:8], "big")
        if flags & 0x3FFF:
            raise ValueError("fragmented IPv4 datagram")
        total = int.from_bytes(ip[2:4], "big")
        src, dst = ".".join(map(str, ip[12:16])), ".".join(map(str, ip[16:20]))
        udp = ip[ihl:total]
        sport, dport, ulen = struct.unpack(">HHH", udp[:6])
        payload = udp[8:ulen]
        time_ns = sec * 10**9 + (frac if nano else frac * 1000)
        if src == server and sport == port:
            yield time_ns, True, dport, payload
        elif dst == server and dport == port:
            yield time_ns, False, sport, payload


def varint(buf, pos):
    width = 1 << (buf[pos] >> 6)
    value = int.from_bytes(buf[pos:pos + width], "big") & ((1 << (8 * width - 2)) - 1)
    return value, pos + width


def decode_pn(largest, truncated, pn_len):
    # RFC 9000 Appendix A.3.
    expected = -1 if largest is None else largest
    expected += 1
    win = 1 << (8 * pn_len)
    hwin, mask = win // 2, win - 1
    candidate = (expected & ~mask) | truncated
    if candidate <= expected - hwin and candidate < (1 << 62) - win:
        return candidate + win
    if candidate > expected + hwin and candidate >= win:
        return candidate - win
    return candidate


def server_hello_suite(crypto):
    if not crypto or crypto[0] != 2:
        return None
    body = crypto[4:]
    sid_len = body[34]
    return int.from_bytes(body[35 + sid_len:37 + sid_len], "big")


def crypto_frames(payload):
    """The CRYPTO frames at offset 0 of an Initial payload, for the ServerHello."""
    pos, found = 0, {}
    while pos < len(payload):
        kind, pos = varint(payload, pos)
        if kind in (0, 1):
            continue
        if kind in (2, 3):
            _, pos = varint(payload, pos)
            _, pos = varint(payload, pos)
            count, pos = varint(payload, pos)
            _, pos = varint(payload, pos)
            for _ in range(2 * count + (3 if kind == 3 else 0)):
                _, pos = varint(payload, pos)
        elif kind == 6:
            off, pos = varint(payload, pos)
            length, pos = varint(payload, pos)
            found[off] = payload[pos:pos + length]
            pos += length
        elif kind == 0x1C:
            for _ in range(2):
                _, pos = varint(payload, pos)
            length, pos = varint(payload, pos)
            pos += length
        else:
            return found
    return found


class Connection:
    def __init__(self, keylog, client_cid_len):
        # By ClientHello random: aioquic starts a new TLS handshake after a Retry.
        self.keylog = keylog
        self.secrets = next(iter(keylog.values())) if len(keylog) == 1 else {}
        self.client_cid_len = client_cid_len
        self.server_cid_lens = set()
        self.initial_dcid = None  # the client's first DCID, or the last Retry's SCID
        self.version = None       # the version of the last long header packet
        self.suite = None
        self.levels = {}          # (from_server, level, version) -> Keys
        self.phase = {}           # from_server -> (phase bit, Keys, previous Keys)
        self.largest = {}         # (from_server, space) -> largest pn

    def keys_for(self, from_server, level):
        version = self.version
        if level == "initial":
            if self.initial_dcid is None:
                return None
            if (from_server, level, version) not in self.levels:
                self.levels[from_server, level, version] = \
                    initial_keys(self.initial_dcid, version)[from_server]
            return self.levels[from_server, level, version]
        if self.suite is None:
            return None
        labels = {("handshake", False): "CLIENT_HANDSHAKE_TRAFFIC_SECRET",
                  ("handshake", True): "SERVER_HANDSHAKE_TRAFFIC_SECRET",
                  ("zero_rtt", False): "CLIENT_EARLY_TRAFFIC_SECRET",
                  ("one_rtt", False): "CLIENT_TRAFFIC_SECRET_0",
                  ("one_rtt", True): "SERVER_TRAFFIC_SECRET_0"}
        label = labels.get((level, from_server))
        if label is None or label not in self.secrets:
            return None
        if (from_server, level, version) not in self.levels:
            self.levels[from_server, level, version] = Keys(self.suite, self.secrets[label], version)
        return self.levels[from_server, level, version]


SPACES = {"initial": "initial", "handshake": "handshake", "zero_rtt": "app", "one_rtt": "app"}


def split_datagram(datagram, from_server, conn):
    """Yield (kind, packet bytes, pn offset, level, dcid, scid) for each packet (RFC 9000 12.2)."""
    pos = 0
    while pos < len(datagram):
        start = pos
        b0 = datagram[pos]
        if b0 & 0x80:
            version = int.from_bytes(datagram[pos + 1:pos + 5], "big")
            dlen = datagram[pos + 5]
            dcid = datagram[pos + 6:pos + 6 + dlen]
            p = pos + 6 + dlen
            slen = datagram[p]
            scid = datagram[p + 1:p + 1 + slen]
            p += 1 + slen
            if version == 0:
                yield "version_negotiation", datagram[start:], None, None, dcid, scid
                return
            if version not in LONG_TYPES:
                yield "other_version", datagram[start:], None, None, dcid, scid
                return
            level = LONG_TYPES[version][(b0 >> 4) & 3]
            if level == "retry":
                yield "retry", datagram[start:], None, None, dcid, scid
                return
            conn.version = version
            if level == "initial":
                tlen, p = varint(datagram, p)
                p += tlen
            length, p = varint(datagram, p)
            end = p + length
            if end > len(datagram):
                raise ValueError("long header Length runs past the datagram")
            yield "protected", datagram[start:end], p - start, level, dcid, scid
            pos = end
        elif not b0 & 0x40 and start > 0:
            # RFC 9000 17.3.1: a version 1 short header has the Fixed Bit set.
            # Bytes after a long header packet without it are not a QUIC packet.
            # aioquic and Cloudflare append zero bytes to reach 1200 (RFC 9000
            # 14.1: "Initial packets can even be coalesced with invalid
            # packets, which a receiver will discard").
            yield "trailing_bytes", datagram[start:], None, None, b"", b""
            return
        else:
            dlen = conn.client_cid_len if from_server else None
            if dlen is None:
                if len(conn.server_cid_lens) != 1:
                    raise ValueError(f"server connection ID lengths {sorted(conn.server_cid_lens)}")
                dlen = next(iter(conn.server_cid_lens))
            yield "protected", datagram[start:], 1 + dlen, "one_rtt", datagram[start + 1:start + 1 + dlen], b""
            return


def unprotect(conn, from_server, packet, pn_offset, level):
    keys = conn.keys_for(from_server, level)
    if keys is None:
        return None, f"no {level} keys"
    sample = packet[pn_offset + 4:pn_offset + 20]
    if len(sample) < 16:
        return None, "packet too short for a header protection sample"
    mask = keys.mask(sample)
    long = bool(packet[0] & 0x80)
    b0 = packet[0] ^ (mask[0] & (0x0F if long else 0x1F))
    pn_len = (b0 & 3) + 1
    pn_bytes = bytes(a ^ b for a, b in zip(packet[pn_offset:pn_offset + pn_len], mask[1:1 + pn_len]))
    header = bytes([b0]) + packet[1:pn_offset] + pn_bytes
    space = (from_server, SPACES[level])
    pn = decode_pn(conn.largest.get(space), int.from_bytes(pn_bytes, "big"), pn_len)
    ciphertext = packet[pn_offset + pn_len:]
    candidates = [keys]
    if level == "one_rtt":
        phase_bit = (b0 >> 2) & 1
        current = conn.phase.get(from_server, (0, keys, None))
        if phase_bit == current[0]:
            candidates = [current[1]] + ([current[2]] if current[2] else [])
        else:
            candidates = [current[1].next()] + ([current[2]] if current[2] else [])
    for k in candidates:
        try:
            payload = k.open(pn, header, ciphertext)
        except InvalidTag:
            continue
        if level == "one_rtt":
            current = conn.phase.get(from_server, (0, keys, None))
            if k is not current[1] and k is not current[2]:
                conn.phase[from_server] = ((b0 >> 2) & 1, k, current[1])
            elif from_server not in conn.phase:
                conn.phase[from_server] = (0, keys, None)
        conn.largest[space] = max(conn.largest.get(space, pn), pn)
        return (header, payload, pn), None
    return None, "AEAD authentication failed"


def decrypt(directory, suite=None):
    """Two passes when needed: the server's Handshake packets can reach the
    capture before the Initial that carries the ServerHello and its suite."""
    out = decrypt_once(directory, suite)
    if suite is None and out["suite"] is not None and out["undecryptable"]:
        out = decrypt_once(directory, out["suite"])
    (directory / "packets.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return out


def decrypt_once(directory, suite):
    record = json.loads((directory / "connection.json").read_text(encoding="utf-8"))
    keylog = read_keylog(directory / "session.keys") if (directory / "session.keys").stat().st_size else {}
    conn = Connection(keylog, record["local_cid_length"] if "local_cid_length" in record else 8)
    conn.suite = suite
    out = {"packets": [], "unprotected": [], "undecryptable": [], "client_datagrams": []}
    # The connection's local ports: the first client datagram's and the ones it
    # moved to. Datagrams to other ports belong to an earlier connection to the
    # same server address and port.
    ports = {e["rebound_to_port"] for e in record.get("events", []) if isinstance(e, dict)}
    out["other_connections"] = 0
    for time_ns, from_server, local_port, datagram in pcap_udp(directory / "capture.pcap",
                                                               record["address"], record["port"]):
        if not from_server and not out["client_datagrams"]:
            ports.add(local_port)
        if local_port not in ports:
            out["other_connections"] += 1
            continue
        if not from_server:
            out["client_datagrams"].append(datagram.hex())
        for kind, packet, pn_offset, level, dcid, scid in split_datagram(datagram, from_server, conn):
            where = {"from_server": from_server, "time_ns": time_ns, "local_port": local_port}
            if kind != "protected":
                out["unprotected"].append(dict(where, kind=kind, wire=packet.hex()))
                if kind == "retry" and from_server:
                    out["unprotected"][-1]["tag_valid"] = retry_tag_valid(packet, conn.initial_dcid)
                    # RFC 9001 section 5.2: Initial keys from the Retry's Source Connection ID.
                    conn.initial_dcid = scid
                    conn.levels = {k: v for k, v in conn.levels.items() if k[1] != "initial"}
                continue
            if conn.initial_dcid is None and not from_server and level == "initial":
                conn.initial_dcid = dcid
            if from_server and scid:
                conn.server_cid_lens.add(len(scid))
            opened, why = unprotect(conn, from_server, packet, pn_offset, level)
            if opened is None:
                out["undecryptable"].append(dict(where, level=level, reason=why, wire=packet.hex()))
                continue
            header, payload, pn = opened
            if not from_server and level == "initial":
                random = client_hello_random(payload)
                if random is not None and conn.keylog.get(random, conn.secrets) is not conn.secrets:
                    conn.secrets = conn.keylog[random]
                    conn.levels = {k: v for k, v in conn.levels.items() if k[1] == "initial"}
            if from_server and level == "initial" and conn.suite is None:
                hello = crypto_frames(payload).get(0)
                conn.suite = server_hello_suite(hello)
            out["packets"].append(dict(where, header=header.hex(), payload=payload.hex(),
                                       number=pn, wire=packet.hex(), level=level))
    out["suite"] = conn.suite
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directories", type=Path, nargs="+")
    args = parser.parse_args()
    for directory in args.directories:
        try:
            out = decrypt(directory)
        except Exception as error:
            print(f"{directory}: ERROR {type(error).__name__}: {error}")
            continue
        print(f"{directory}: {len(out['packets'])} packets, {len(out['unprotected'])} unprotected, "
              f"{len(out['undecryptable'])} undecryptable"
              + "".join(f" [{u['level']}: {u['reason']}]" for u in out["undecryptable"][:3]))


if __name__ == "__main__":
    main()
