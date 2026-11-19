#!/usr/bin/env python3
"""Authenticate and decode the TLS records captured by tls_capture.py."""

import hashlib
import hmac
import json
from pathlib import Path

from cryptography.hazmat.primitives.ciphers.aead import AESCCM, AESGCM, ChaCha20Poly1305


# Cipher suite: hash, AEAD for a key, key length, tag length (RFC 8446 B.4).
SUITES = {
    0x1301: ("sha256", AESGCM, 16, 16),
    0x1302: ("sha384", AESGCM, 32, 16),
    0x1303: ("sha256", ChaCha20Poly1305, 32, 16),
    0x1304: ("sha256", AESCCM, 16, 16),
    0x1305: ("sha256", lambda key: AESCCM(key, tag_length=8), 16, 8),
}


def expand(secret, name, label, length):
    label = b"tls13 " + label
    info = length.to_bytes(2, "big") + bytes([len(label)]) + label + b"\x00"
    if length > hashlib.new(name).digest_size:
        raise ValueError("TLS key or IV needs more than one HKDF block")
    return hmac.digest(secret, info + b"\x01", name)[:length]


def read_keylog(path):
    entries = {}
    for line in path.read_text(encoding="ascii").splitlines():
        if not line or line.startswith("#"):
            continue
        label, random, secret = line.split()
        key = bytes.fromhex(random), label
        if key in entries and entries[key] != bytes.fromhex(secret):
            raise ValueError("inconsistent key log")
        entries[key] = bytes.fromhex(secret)
    return entries


def messages(buffer):
    while len(buffer) >= 4:
        stop = 4 + int.from_bytes(buffer[1:4], "big")
        if len(buffer) < stop:
            return
        kind, body = buffer[0], bytes(buffer[4:stop])
        del buffer[:stop]
        yield kind, body


HELLO_RETRY_RANDOM = bytes.fromhex(
    "cf21ad74e59a6111be1d8c021e65b891c2a211167abb8c5e079e09e2c8a8339c")


def records(directory):
    capture = json.loads((directory / "records.json").read_text(encoding="utf-8"))
    if capture["capture_error"] is not None:
        raise ValueError(f"{directory.name}: {capture['capture_error']}")
    keylog = directory / "session.keys"
    keys = read_keylog(keylog) if keylog.exists() else {}
    pending = [bytearray(), bytearray()]
    handshake_finished = [False, False]
    # The current application traffic secret of each side, once it is in use;
    # each KeyUpdate replaces it (RFC 8446 7.2).
    application = [None, None]
    index = [0, 0]
    random = None
    suite = None
    transcript = bytearray()
    for event in capture["records"]:
        server = event["from_server"]
        if event.get("reset") or event.get("eof"):
            # The relay saw this side's TCP reset or close; no record carries it.
            continue
        wire = bytes.fromhex(event["wire"])
        if len(wire) < 5 or len(wire) != 5 + int.from_bytes(wire[3:5], "big"):
            raise ValueError("incomplete TLS record")
        protected = wire[0] == 23
        padding = 0
        tag = 16
        if protected:
            hash_name, aead, key_length, tag = SUITES[suite]
            prefix = "SERVER" if server else "CLIENT"
            if handshake_finished[server]:
                if application[server] is None:
                    application[server] = keys.get((random, prefix + "_TRAFFIC_SECRET_0"))
                secret = application[server]
            else:
                secret = keys.get((random, prefix + "_HANDSHAKE_TRAFFIC_SECRET"))
            if secret is None:
                # The client logged no secret for this record (it gave up on
                # the handshake before deriving it): the record stays closed.
                yield {"server": server, "header": wire[:5], "content": wire[5:], "kind": None,
                       "protected": True, "padding": 0, "tag": tag, "opaque": True}
                continue
            key = expand(secret, hash_name, b"key", key_length)
            iv = expand(secret, hash_name, b"iv", 12)
            nonce = (int.from_bytes(iv, "big") ^ index[server]).to_bytes(12, "big")
            inner = aead(key).decrypt(nonce, wire[5:], wire[:5])
            unpadded = inner.rstrip(b"\x00")
            if not unpadded:
                raise ValueError("TLS inner plaintext has no content type")
            padding = len(inner) - len(unpadded)
            kind, content = unpadded[-1], unpadded[:-1]
            index[server] += 1
        else:
            kind, content = wire[0], wire[5:]
        if kind == 22:
            pending[server].extend(content)
            for msg_type, body in messages(pending[server]):
                if msg_type == 1 and not server:
                    random = body[2:34]
                elif msg_type == 2 and server:
                    offset = 35 + body[34]
                    suite = int.from_bytes(body[offset:offset + 2], "big")
                    if body[2:34] == HELLO_RETRY_RANDOM:
                        # RFC 8446 4.4.1: ClientHello1 is replaced by message_hash.
                        digest = hashlib.new(SUITES[suite][0], transcript).digest()
                        transcript = bytearray(bytes([254, 0, 0, len(digest)]) + digest)
                elif msg_type == 20 and not handshake_finished[server]:
                    hash_name = SUITES[suite][0]
                    prefix = "SERVER" if server else "CLIENT"
                    secret = keys[random, prefix + "_HANDSHAKE_TRAFFIC_SECRET"]
                    digest = hashlib.new(hash_name, transcript).digest()
                    finished_key = expand(secret, hash_name, b"finished", len(digest))
                    if not hmac.compare_digest(body, hmac.digest(finished_key, digest, hash_name)):
                        raise ValueError(f"Finished verification failed for {prefix}")
                    handshake_finished[server] = True
                    index[server] = 0
                elif msg_type == 24:
                    # RFC 8446 7.2: the sender's next records use
                    # HKDF-Expand-Label(secret, "traffic upd", "", Hash.length).
                    if not handshake_finished[server] or not protected:
                        raise ValueError("KeyUpdate before the sender's Finished")
                    hash_name = SUITES[suite][0]
                    size = hashlib.new(hash_name).digest_size
                    application[server] = expand(application[server], hash_name,
                                                 b"traffic upd", size)
                    index[server] = 0
                # The transcript ends with the client's Finished; tickets and
                # key updates are not part of it (RFC 8446 4.4.1, 4.6).
                if not handshake_finished[False] and msg_type not in (4, 24):
                    transcript.extend(bytes([msg_type]) + len(body).to_bytes(3, "big") + body)
        yield {"server": server, "header": wire[:5], "content": content, "kind": kind,
               "protected": protected, "padding": padding, "tag": tag, "opaque": False}


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    for index, record in enumerate(records(args.directory)):
        print(index, "server" if record["server"] else "client", record["kind"],
              len(record["content"]), "protected" if record["protected"] else "plaintext",
              record["content"].hex() if record["kind"] == 21 else "")


if __name__ == "__main__":
    main()
