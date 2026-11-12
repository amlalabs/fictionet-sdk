"""Drives a PLC on 127.0.0.1 with the snap7 client (python-snap7 2.x, which
bundles the snap7 C library) and prints what snap7 decoded, as JSON, one
operation a key. tests/s7_diff.rs runs it against a Fictionet world and
compares each value with what the world's PLC holds.

Usage: snap7_client.py PORT
"""

import ctypes
import json
import struct
import sys

import snap7
from snap7.type import Area, Block


def block(kind, number, mc7):
    """An S7 block in load memory form: the compact header, the MC7 code
    and the footer, with its load length and MC7 length set."""
    footer = bytes(20) + b"AUTHOR\0\0" + b"FAMILY\0\0" + b"NAME\0\0\0\0" + bytes([0x11, 0, 0, 0]) + bytes(8)
    total = 36 + len(mc7) + len(footer)
    header = struct.pack(
        ">HBBBBHIIIHIHHHHH",
        0x7070, 1, 1, 1, kind, number, total, 0, 0, 0, 0, 0, 0, 0, 0, len(mc7)
    )
    return header + mc7 + footer


def run(port):
    out = {}
    client = snap7.client.Client()
    client.connect("127.0.0.1", 0, 2, port)

    def op(name, f):
        try:
            out[name] = f()
        except Exception as error:  # every failure is a value the test compares
            out[name] = {"error": str(error)}

    op("pdu", client.get_pdu_length)
    op("db1_head", lambda: list(client.db_read(1, 0, 16)))
    op("db1_write", lambda: client.db_write(1, 100, bytearray(range(10))) or 0)
    op("db1_back", lambda: list(client.db_read(1, 100, 10)))
    op("db_missing", lambda: list(client.db_read(77, 0, 4)))
    op("flags_write", lambda: client.write_area(Area.MK, 0, 4, bytearray([0x55])) or 0)
    op("flags", lambda: list(client.read_area(Area.MK, 0, 0, 8)))
    op("inputs", lambda: list(client.read_area(Area.PE, 0, 0, 8)))

    def szl(id_, index):
        s = client.read_szl(id_, index)
        n = s.Header.LengthDR * s.Header.NDR
        return {"len": s.Header.LengthDR, "count": s.Header.NDR,
                "data": bytes(b & 0xFF for b in s.Data[:n]).hex()}

    op("szl_0011", lambda: szl(0x0011, 0))
    op("szl_001c", lambda: szl(0x001C, 0))
    op("szl_missing", lambda: szl(0x0A00, 0))

    def cpu_info():
        i = client.get_cpu_info()
        return {k: getattr(i, k).decode("latin-1").rstrip("\0") for k in
                ["ModuleTypeName", "SerialNumber", "ASName", "Copyright", "ModuleName"]}

    op("cpu_info", cpu_info)

    def order_code():
        c = client.get_order_code()
        return {"code": c.OrderCode.decode("latin-1"), "version": [c.V1 & 0xFF, c.V2 & 0xFF, c.V3 & 0xFF]}

    op("order_code", order_code)
    op("state", client.get_cpu_state)

    def protection():
        p = client.get_protection()
        return [p.sch_schal, p.sch_par, p.sch_rel, p.bart_sch, p.anl_sch]

    op("protection", protection)

    def counts():
        b = client.list_blocks()
        return {k: getattr(b, k) for k in
                ["OBCount", "FBCount", "FCCount", "SFBCount", "SFCCount", "DBCount", "SDBCount"]}

    op("blocks", counts)
    def dbs():
        # The wrapper hands back the whole buffer; the count snap7 read is
        # in the call's last argument.
        data = (ctypes.c_uint16 * 1000)()
        count = ctypes.c_int(1000)
        result = client._lib.Cli_ListBlocksOfType(client._s7_client, Block.DB.ctype, ctypes.byref(data), ctypes.byref(count))
        if result != 0:
            raise RuntimeError(f"Cli_ListBlocksOfType: {result}")
        return list(data[: count.value])

    op("dbs", dbs)

    def info():
        i = client.get_block_info(Block.DB, 1)
        return {"number": i.BlkNumber, "mc7": i.MC7Size, "load": i.LoadSize, "lang": i.BlkLang}

    op("block_info", info)
    op("block_info_missing", lambda: client.get_block_info(Block.FB, 99).BlkNumber)

    def upload():
        data, size = client.full_upload(Block.OB, 1)
        return bytes(data[:size]).hex()

    op("upload", upload)
    download = block(0x0A, 7, bytes(range(200)) * 3)
    out["download_sent"] = download.hex()
    # The wrapper raises on an error and returns nothing on success.
    op("download", lambda: client.download(bytearray(download), 7) or 0)
    op("stop", client.plc_stop)
    op("state_stopped", client.get_cpu_state)
    op("start", client.plc_hot_start)
    op("state_started", client.get_cpu_state)
    op("delete", lambda: client.delete(Block.FC, 3))
    client.disconnect()
    print(json.dumps(out))


if __name__ == "__main__":
    run(int(sys.argv[1]))
