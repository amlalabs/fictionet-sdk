#!/usr/bin/env python3
"""Summarize what each TLS capture exercises: HelloRetryRequest, PSK
resumption, key updates, ALPN, cipher suite, alerts, and the HTTP/1.1
status lines, chunked bodies and response counts inside."""

import argparse
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))  # run with python3 -I
from tls_decrypt import HELLO_RETRY_RANDOM, messages, records  # noqa: E402


def extensions(body, offset):
    end = offset + 2 + int.from_bytes(body[offset:offset + 2], "big")
    offset += 2
    while offset < end:
        kind = int.from_bytes(body[offset:offset + 2], "big")
        length = int.from_bytes(body[offset + 2:offset + 4], "big")
        yield kind, body[offset + 4:offset + 4 + length]
        offset += 4 + length


def summarize(directory):
    facts = {"hrr": False, "psk": False, "keyUpdate": [], "alpn": None, "suite": None,
             "alerts": [], "statuses": [], "chunked": 0}
    pending = [bytearray(), bytearray()]
    server_data = bytearray()
    for r in records(directory):
        if r.get("opaque"):
            continue
        side = "server" if r["server"] else "client"
        if r["kind"] == 21:
            facts["alerts"].append(f"{side}:{r['content'].hex()}")
        if r["kind"] == 23 and r["server"]:
            server_data.extend(r["content"])
        if r["kind"] != 22:
            continue
        pending[r["server"]].extend(r["content"])
        for kind, body in messages(pending[r["server"]]):
            if kind == 2:
                if body[2:34] == HELLO_RETRY_RANDOM:
                    facts["hrr"] = True
                    continue
                offset = 35 + body[34]
                facts["suite"] = hex(int.from_bytes(body[offset:offset + 2], "big"))
                facts["psk"] = any(k == 41 for k, _ in extensions(body, offset + 3))
            elif kind == 8:
                for k, v in extensions(body, 0):
                    if k == 16:
                        facts["alpn"] = v[3:].decode("latin-1")
            elif kind == 24:
                facts["keyUpdate"].append(f"{side}:{body.hex()}")
    for match in re.finditer(rb"HTTP/1\.[01] (\d{3})", bytes(server_data)):
        facts["statuses"].append(int(match.group(1)))
    facts["chunked"] = len(re.findall(rb"\r\ntransfer-encoding:[ \t]*chunked", bytes(server_data),
                                      re.IGNORECASE))
    return facts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    args = parser.parse_args()
    for path in sorted(args.captures.rglob("records.json"), key=lambda p: p.parent.name):
        print(path.parent.name, summarize(path.parent))


if __name__ == "__main__":
    main()
