#!/usr/bin/env python3
"""Capture TCP connections with a packet tap.

Without --targets: predetermined Linux exchanges over the loopback device of a
private network namespace. With --targets: connections from this host to the
public servers listed in a JSON file, tapped on --interface. Run that mode as
root inside a network namespace whose only route out is that interface (see
tcp_netns.sh), so the tap sees every packet of each connection, with
segmentation and checksum offloads switched off on the interface.
"""

import argparse
import json
import os
from pathlib import Path
import platform
import socket
import ssl
import struct
import subprocess
import threading
import time

ETH_ALL, SOL_PACKET, PACKET_AUXDATA, PACKET_STATISTICS = 3, 263, 8, 6
CHECKSUM_NOT_READY = 1 << 3
PACKET_OUTGOING = 4
USER_AGENT = "fictionet-tracecheck/1"


def read_to_eof(sock, cap=None):
    received = bytearray()
    while chunk := sock.recv(65536):
        received.extend(chunk)
        if cap is not None and len(received) >= cap:
            break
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


class Tap:
    """Every frame on one device, read by a thread so the socket never fills."""

    def __init__(self, interface):
        self.sock = socket.socket(socket.AF_PACKET, socket.SOCK_DGRAM, socket.htons(ETH_ALL))
        self.sock.bind((interface, ETH_ALL))
        self.sock.setsockopt(SOL_PACKET, PACKET_AUXDATA, 1)
        if os.geteuid() == 0:
            self.sock.setsockopt(socket.SOL_SOCKET, 33, 1 << 28)  # SO_RCVBUFFORCE
        self.sock.settimeout(0.2)
        self.frames = []
        self.lock = threading.Lock()
        self.running = True
        self.thread = threading.Thread(target=self.run, daemon=True)
        self.thread.start()

    def run(self):
        while self.running:
            try:
                packet, ancillary, flags, address = self.sock.recvmsg(65575, socket.CMSG_SPACE(20))
            except TimeoutError:
                continue
            if flags & (socket.MSG_TRUNC | socket.MSG_CTRUNC):
                raise ValueError("truncated packet capture")
            status, = [struct.unpack_from("=I", data)[0] for level, kind, data in ancillary
                       if level == SOL_PACKET and kind == PACKET_AUXDATA]
            with self.lock:
                self.frames.append((address[2], packet, bool(status & CHECKSUM_NOT_READY)))

    def take(self):
        with self.lock:
            frames, self.frames = self.frames, []
        return frames

    def drops(self):
        _, dropped = struct.unpack("=II", self.sock.getsockopt(SOL_PACKET, PACKET_STATISTICS, 8))
        return dropped

    def close(self):
        self.running = False
        self.thread.join()
        self.sock.close()


def ip_fields(packet):
    """(protocol, payload offset, source, destination) of an IP packet without
    extension headers, or None."""
    if len(packet) >= 20 and packet[0] >> 4 == 4:
        return packet[9], (packet[0] & 15) * 4, packet[12:16], packet[16:20]
    if len(packet) >= 40 and packet[0] >> 4 == 6:
        return packet[6], 40, packet[8:24], packet[24:40]
    return None


def capture(family, first_closer, payload):
    with socket.socket(socket.AF_PACKET, socket.SOCK_DGRAM, socket.htons(ETH_ALL)) as tap:
        tap.bind(("lo", ETH_ALL))
        tap.setsockopt(SOL_PACKET, PACKET_AUXDATA, 1)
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
                       if level == SOL_PACKET and kind == PACKET_AUXDATA]
            if end > len(packet):
                raise ValueError("incomplete IP payload")
            packets.append({"ip": packet[:end].hex(),
                            "checksum_partial": bool(status & CHECKSUM_NOT_READY)})
        return {"client_port": client_port, "server_port": server_port, "packets": packets}


def loopback(args):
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
    return {name: capture(family, closer, payload)
            for name, family, closer, payload in scenarios}


def http_request(target, method):
    lines = [f"{method} {target.get('path', '/')} HTTP/1.1", f"Host: {target['host']}",
             f"User-Agent: {USER_AGENT}", "Accept: */*", "Connection: close"]
    if "range" in target:
        lines.append(f"Range: bytes={target['range']}")
    return ("\r\n".join(lines) + "\r\n\r\n").encode()


def run_scenario(target, family, address):
    """Open one connection and run the target's scenario. Returns the local and
    remote ports and a short note on what happened."""
    kind = target["scenario"]
    port = target.get("port", 443 if kind in ("tls", "tlsGet") else 80)
    raw = socket.socket(family, socket.SOCK_STREAM)
    raw.settimeout(15)
    raw.connect((address, port))
    local_port = raw.getsockname()[1]
    cap = target.get("cap", 400_000)
    note = ""
    if kind in ("tls", "tlsGet"):
        context = ssl.create_default_context()
        sock = context.wrap_socket(raw, server_hostname=target["host"])
        sock.sendall(http_request(target, "HEAD" if kind == "tls" else "GET"))
        try:
            body = read_to_eof(sock, cap)
        except (ssl.SSLEOFError, ConnectionResetError) as error:
            body, note = b"", type(error).__name__
        note = note or f"{len(body)} octets"
        if len(body) >= cap:
            raw.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
            note += ", aborted"
        sock.close()
    else:
        sock = raw
        sock.sendall(http_request(target, "GET" if kind in ("get", "halfClose") else "HEAD"))
        if kind == "halfClose":
            sock.shutdown(socket.SHUT_WR)
        if kind == "abort":
            first = sock.recv(65536)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
            note = f"{len(first)} octets, then reset"
        else:
            try:
                body = read_to_eof(sock, cap)
                note = f"{len(body)} octets"
                if len(body) >= cap:
                    sock.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
                    note += ", aborted"
            except ConnectionResetError:
                note = "reset by peer"
        sock.close()
    return local_port, port, note


def quotes_connection(packet, offset, ports):
    """An ICMP or ICMPv6 error that quotes a TCP header with these ports."""
    inner = packet[offset + 8:]
    fields = ip_fields(inner)
    if fields is None or fields[0] != socket.IPPROTO_TCP or len(inner) < fields[1] + 4:
        return False
    return set(struct.unpack_from("!HH", inner, fields[1])) == set(ports)


def internet(args):
    targets = json.loads(args.targets.read_text(encoding="utf-8"))
    tap = Tap(args.interface)
    connections = {}
    try:
        for target in targets:
            family = socket.AF_INET6 if target.get("ipv6") else socket.AF_INET
            address = socket.getaddrinfo(target["host"], None, family, socket.SOCK_STREAM)[0][4][0]
            tap.take()
            started = time.time_ns()
            try:
                local_port, port, note = run_scenario(target, family, address)
            except (OSError, ValueError) as error:
                print(f"{target['name']}: {target['host']} failed: {error!r}", flush=True)
                time.sleep(args.pause)
                continue
            time.sleep(args.pause)
            ports = (local_port, port)
            packets, icmp = [], []
            for kind, packet, partial in tap.take():
                fields = ip_fields(packet)
                if fields is None:
                    continue
                protocol, offset, _, _ = fields
                if protocol == socket.IPPROTO_TCP and len(packet) >= offset + 4:
                    if set(struct.unpack_from("!HH", packet, offset)) == set(ports):
                        packets.append({"ip": packet.hex(), "checksum_partial": partial,
                                        "outgoing": kind == PACKET_OUTGOING})
                elif protocol in (1, 58) and quotes_connection(packet, offset, ports):
                    icmp.append({"ip": packet.hex(), "outgoing": kind == PACKET_OUTGOING})
            connections[target["name"]] = {
                "host": target["host"], "address": address, "scenario": target["scenario"],
                "note": note, "started_ns": started,
                "client_port": local_port, "server_port": port,
                "packets": packets, "icmp": icmp}
            print(f"{target['name']}: {target['host']} {address} {target['scenario']} "
                  f"{note}, {len(packets)} packets, {len(icmp)} ICMP", flush=True)
        if tap.drops():
            raise ValueError(f"the tap dropped {tap.drops()} frames")
    finally:
        tap.close()
    return connections


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--targets", type=Path, help="JSON list of public servers to connect to")
    parser.add_argument("--interface", help="device to tap in --targets mode")
    parser.add_argument("--netem", help="the netem settings in force, recorded with the capture")
    parser.add_argument("--pause", type=float, default=2.0,
                        help="seconds to wait after each connection for its last packets")
    parser.add_argument("--parent-netns", type=int, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.targets:
        connections = internet(args)
    else:
        connections = loopback(args)
    result = {
        "linux": platform.release(),
        "captured_at_ns": time.time_ns(),
        "connections": connections,
    }
    if args.targets:
        result["interface"] = args.interface
        result["netem"] = args.netem
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
