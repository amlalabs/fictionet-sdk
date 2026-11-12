"""Drives a Modbus/TCP server with pymodbus and prints what pymodbus
decoded, as JSON, for tests/ot_diff.rs to compare with the device.

Usage: modbus.py HOST PORT
"""

import json
import sys

from pymodbus.client import ModbusTcpClient


def stream(client, code):
    """Every object a stream with `code` reads, following next object id."""
    objects = {}
    conformity = None
    object_id = 0
    responses = 0
    while True:
        rr = client.read_device_information(read_code=code, object_id=object_id)
        if rr.isError():
            return {"error": rr.exception_code}
        responses += 1
        conformity = rr.conformity
        for key, value in rr.information.items():
            objects[str(key)] = value.hex()
        if not rr.more_follows:
            break
        object_id = rr.next_object_id
    return {"objects": objects, "conformity": conformity, "responses": responses}


def main():
    host, port = sys.argv[1], int(sys.argv[2])
    client = ModbusTcpClient(host, port=port)
    if not client.connect():
        raise SystemExit("could not connect")
    out = {}
    out["streams"] = {str(code): stream(client, code) for code in (1, 2, 3)}
    individual = {}
    for object_id in (0, 1, 2, 4, 5, 0x80, 0x81, 0x90):
        rr = client.read_device_information(read_code=4, object_id=object_id)
        if rr.isError():
            individual[str(object_id)] = {"error": rr.exception_code}
        else:
            individual[str(object_id)] = {
                "objects": {str(k): v.hex() for k, v in rr.information.items()}
            }
    out["individual"] = individual

    values = [1, 2, 3, 0xFFFF, 0x1234]
    client.write_registers(10, values)
    out["registers"] = client.read_holding_registers(8, count=9).registers
    coils = [True, False, True, True, False, False, True]
    client.write_coils(3, coils)
    out["coils"] = client.read_coils(0, count=12).bits[:12]
    rr = client.read_holding_registers(60, count=10)
    out["past_the_end"] = rr.exception_code if rr.isError() else None
    rr = client.read_input_registers(0, count=1)
    out["unsupported"] = rr.exception_code if rr.isError() else None
    client.close()
    print(json.dumps(out))


main()
