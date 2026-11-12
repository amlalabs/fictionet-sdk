"""Drives a FINS server with the fins library over TCP and UDP and prints
what the library decoded, as JSON, for tests/ot_diff.rs to compare with
the controller.

Usage: fins.py HOST TCP_PORT UDP_PORT
"""

import json
import sys

from fins.fins_common import FinsResponseFrame
from fins.tcp import TCPFinsConnection
from fins.udp import UDPFinsConnection


def end_code(response):
    frame = FinsResponseFrame()
    frame.from_bytes(response)
    return int.from_bytes(frame.end_code, "big")


def session(conn):
    out = {}
    out["write_in_run"] = end_code(conn.write(1, "d", 100, "ui").bytes())
    out["stop"] = end_code(conn.change_to_program_mode())
    out["write"] = end_code(conn.write([1000, 0xFFFF, 0x1234], "d", 101, "ui").bytes())
    out["read"] = conn.read("d", 100, "ui", 5)
    conn.write(0x12345678, "d", 200, "udi")
    out["dint"] = conn.read("d", 200, "udi")
    out["run"] = end_code(conn.change_to_run_mode())
    # ERROR LOG READ, which the controller does not implement.
    response = conn.execute_fins_command_frame(
        conn.fins_command_frame(b"\x21\x02", b"\x00\x00\x00\x01", service_id=b"\x42")
    )
    out["undefined"] = end_code(response)
    frame = FinsResponseFrame()
    frame.from_bytes(response)
    out["service"] = frame.header.sid[0]
    out["sent_service"] = 0x42
    return out


def main():
    host, tcp_port, udp_port = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    result = {}
    tcp = TCPFinsConnection()
    tcp.connect(host, tcp_port)
    result["tcp"] = session(tcp)
    result["tcp"]["server_node"] = tcp.dest_node_add
    udp = UDPFinsConnection()
    udp.connect(host, udp_port, bind_port=0)
    udp.dest_node_add = 1
    result["udp"] = session(udp)
    print(json.dumps(result))


main()
