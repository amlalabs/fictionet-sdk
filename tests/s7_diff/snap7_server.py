"""Runs the snap7 server (python-snap7 2.x, the snap7 C library) on
127.0.0.1 for tests/s7_diff.rs to drive with Fictionet's client.

It serves data block 1 and the flags with known bytes, prints the port and
"ready", and waits for a line on stdin. Then it reads the system status
lists its own snap7 client decodes from it, and prints them, with the bytes
data block 1 and the flags hold after Fictionet's client wrote to them, as
one line of JSON.

Usage: snap7_server.py PORT
"""

import ctypes
import json
import sys

import snap7
from snap7.type import SrvArea


def main(port):
    server = snap7.server.Server()
    db1 = (ctypes.c_ubyte * 64)(*[(i * 3) % 256 for i in range(64)])
    flags = (ctypes.c_ubyte * 32)(*range(32))
    server.register_area(SrvArea.DB, 1, db1)
    server.register_area(SrvArea.MK, 0, flags)
    server.start(tcp_port=port)
    print("ready", flush=True)
    sys.stdin.readline()

    client = snap7.client.Client()
    client.connect("127.0.0.1", 0, 2, port)
    lists = {}
    for id_ in (0x0011, 0x001C):
        s = client.read_szl(id_, 0)
        n = s.Header.LengthDR * s.Header.NDR
        lists[f"{id_:04x}"] = {
            "len": s.Header.LengthDR,
            "count": s.Header.NDR,
            "data": bytes(b & 0xFF for b in s.Data[:n]).hex(),
        }
    client.disconnect()
    print(json.dumps({"db1": list(db1), "flags": list(flags), "szl": lists}), flush=True)
    server.stop()
    server.destroy()


if __name__ == "__main__":
    main(int(sys.argv[1]))
