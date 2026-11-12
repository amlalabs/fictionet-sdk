"""Drives a MELSEC MC protocol (3E binary) server with pymcprotocol and
prints what pymcprotocol decoded, as JSON, for tests/ot_diff.rs to compare
with the station.

Usage: slmp.py HOST PORT
"""

import json
import sys

import pymcprotocol
from pymcprotocol.mcprotocolerror import MCProtocolError


def code_of(call):
    try:
        call()
        return 0
    except MCProtocolError as error:
        return int(error.errorcode, 16)


def main():
    host, port = sys.argv[1], int(sys.argv[2])
    plc = pymcprotocol.Type3E(plctype="Q")
    plc.connect(host, port)
    out = {}
    out["cpu"] = list(plc.read_cputype())
    plc.batchwrite_wordunits("D100", [1, -1, 0x1234])
    out["words"] = plc.batchread_wordunits("D99", 5)
    plc.batchwrite_bitunits("M3", [1, 0, 1, 1, 0])
    out["bits"] = plc.batchread_bitunits("M0", 9)
    out["bit_words"] = plc.batchread_wordunits("M0", 1)
    out["past_the_end"] = code_of(lambda: plc.batchread_wordunits("D1020", 10))
    out["stop"] = code_of(plc.remote_stop)
    out["run"] = code_of(lambda: plc.remote_run(clear_mode=0))
    plc.close()
    print(json.dumps(out))


main()
