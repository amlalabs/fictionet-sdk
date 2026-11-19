#!/usr/bin/env python3
"""Capture predetermined Linux TCP exchanges in a private network namespace."""

import argparse
import json
import os
from pathlib import Path
import platform
import socket
import struct
import subprocess
import time


def read_to_eof(sock):
    received = bytearray()
    while chunk := sock.recv(4096):
        received.extend(chunk)
    return bytes(received)


def exchange(family, first_closer, data):
    host = "::1" if family == socket.AF_INET6 else "127.0.0.1"
    with (socket.socket(family, socket.SOCK_STREAM) as listener,
          socket.socket(family, socket.SOCK_STREAM) as client):
        listener.settimeout(2)
        client.settimeout(2)
        listener.bind((host, 0))
        listener.listen()
        client.connect(listener.getsockname())
        with listener.accept()[0] as server:
            server.settimeout(2)
            client_port = client.getsockname()[1]
            server_port = server.getsockname()[1]
            if first_closer == "client":
                if data:
                    client.sendall(data)
                client.shutdown(socket.SHUT_WR)
                received = read_to_eof(server)
                if received != data:
                    raise ValueError("server did not receive the request")
                if received:
                    server.sendall(received)
                server.shutdown(socket.SHUT_WR)
                if read_to_eof(client) != data:
                    raise ValueError("client did not receive the echo")
            else:
                server.sendall(data)
                server.shutdown(socket.SHUT_WR)
                if read_to_eof(client) != data:
                    raise ValueError("client did not receive the response")
                client.shutdown(socket.SHUT_WR)
                if read_to_eof(server):
                    raise ValueError("unexpected client data")
    return client_port, server_port


def capture(family, first_closer, payload):
    eth_all, sol_packet, packet_auxdata = 3, 263, 8
    checksum_not_ready = 1 << 3
    with socket.socket(socket.AF_PACKET, socket.SOCK_DGRAM, socket.htons(eth_all)) as tap:
        tap.bind(("lo", eth_all))
        tap.setsockopt(sol_packet, packet_auxdata, 1)
        client_port, server_port = exchange(family, first_closer, payload)
        tap.setblocking(False)
        packets = []
        while True:
            try:
                packet, ancillary, flags, address = tap.recvmsg(65575, socket.CMSG_SPACE(20))
            except BlockingIOError:
                break
            if address[2] != socket.PACKET_HOST:
                continue
            if flags & (socket.MSG_TRUNC | socket.MSG_CTRUNC):
                raise ValueError("truncated packet capture")
            if packet[0] >> 4 == 4 and packet[9] == socket.IPPROTO_TCP:
                start = (packet[0] & 15) * 4
                end = int.from_bytes(packet[2:4], "big")
            elif packet[0] >> 4 == 6 and packet[6] == socket.IPPROTO_TCP:
                start = 40
                end = 40 + int.from_bytes(packet[4:6], "big")
            else:
                continue
            ports = struct.unpack_from("!HH", packet, start)
            if set(ports) != {client_port, server_port}:
                continue
            status, = [struct.unpack_from("=I", data)[0] for level, kind, data in ancillary
                       if level == sol_packet and kind == packet_auxdata]
            if end > len(packet):
                raise ValueError("incomplete IP payload")
            packets.append({"ip": packet[:end].hex(),
                            "checksum_partial": bool(status & checksum_not_ready)})
        return {"client_port": client_port, "server_port": server_port, "packets": packets}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--parent-netns", type=int, help=argparse.SUPPRESS)
    args = parser.parse_args()
    namespace = os.stat("/proc/self/ns/net").st_ino
    if args.parent_netns is None:
        os.execvp("unshare", ["unshare", "--user", "--map-root-user", "--net", "--",
                             "python3", str(Path(__file__).resolve()), str(args.output),
                             "--parent-netns", str(namespace)])
    if (namespace == args.parent_netns or os.geteuid() != 0
            or Path("/proc/self/uid_map").read_text().split()[:3] == ["0", "0", "4294967295"]
            or socket.if_nameindex() != [(1, "lo")]):
        raise ValueError("capture needs a newly isolated loopback device")
    subprocess.run(["ip", "link", "set", "lo", "up"], check=True)
    scenarios = [
        ("ipv4Empty", socket.AF_INET, "client", b""),
        ("ipv4Echo", socket.AF_INET, "client", b"trace"),
        ("ipv6ServerClose", socket.AF_INET6, "server", b"hello"),
    ]
    result = {
        "linux": platform.release(),
        "captured_at_ns": time.time_ns(),
        "connections": {name: capture(family, closer, payload)
                        for name, family, closer, payload in scenarios},
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
