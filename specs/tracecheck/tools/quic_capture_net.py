#!/usr/bin/env python3
"""Capture QUIC and HTTP/3 to public servers: the wire at the interface, client keys logged.

Each connection gets its own directory with `capture.pcap` (tcpdump on the
interface, UDP to the server's address and port only), `session.keys` (the
client's TLS secrets in SSLKEYLOGFILE format, written by aioquic) and
`connection.json` (what the client did and saw). `quic_decrypt.py` turns a
directory into `packets.json` for `quic_to_lean.py`.

Scenarios, one connection each:
  basic     requests over one connection; stores the session ticket
  resume    the stored ticket, requests sent as 0-RTT before the handshake ends
  mobility  a request, then a new connection ID on a new local port (RFC 9000
            section 9), a key update (RFC 9001 section 6), and another request
  vn        a first Initial of a reserved version (RFC 9000 section 15), so the
            server answers with Version Negotiation; the client then uses v1

Run as an unprivileged user with passwordless sudo for tcpdump.
"""

import argparse
import asyncio
import json
import os
from pathlib import Path
import signal
import socket
import ssl
import subprocess
import time

import aioquic
from aioquic.asyncio import QuicConnectionProtocol, connect
from aioquic.h3.connection import H3_ALPN, H3Connection
from aioquic.h3.events import DataReceived, HeadersReceived
from aioquic.quic.configuration import QuicConfiguration
from aioquic.buffer import Buffer
from aioquic.quic.events import QuicEvent
from aioquic.quic.packet import pull_quic_transport_parameters

USER_AGENT = b"fictionet-tracecheck/1 (+https://fictionet.com)"
RESERVED_VERSION = 0x1A2A3A4A


class Client(QuicConnectionProtocol):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.http = H3Connection(self._quic)
        self.responses = {}
        # aioquic parses the server's transport parameters but keeps no
        # disable_active_migration; keep them here to honour it (RFC 9000 9).
        self.peer_parameters = None
        parse = self._quic._parse_transport_parameters

        def keep(data, from_session_ticket=False):
            self.peer_parameters = pull_quic_transport_parameters(Buffer(data=data))
            return parse(data, from_session_ticket)

        self._quic._parse_transport_parameters = keep

    def quic_event_received(self, event: QuicEvent):
        for message in self.http.handle_event(event):
            if message.stream_id not in self.responses:
                continue
            future, record = self.responses[message.stream_id]
            if isinstance(message, HeadersReceived):
                record["headers"].append([[k.decode(), v.decode(errors="replace")]
                                          for k, v in message.headers])
            if isinstance(message, DataReceived):
                record["body_bytes"] += len(message.data)
            if message.stream_ended and not future.done():
                future.set_result(record)

    async def request(self, host, method, path):
        stream = self._quic.get_next_available_stream_id()
        future = asyncio.get_running_loop().create_future()
        record = {"method": method, "path": path, "stream": stream, "headers": [], "body_bytes": 0}
        self.responses[stream] = (future, record)
        self.http.send_headers(stream, [
            (b":method", method.encode()), (b":scheme", b"https"),
            (b":authority", host.encode()), (b":path", path.encode()),
            (b"user-agent", USER_AGENT), (b"accept", b"*/*")], end_stream=True)
        self.transmit()
        return await asyncio.wait_for(future, 10)

    async def rebind(self):
        """RFC 9000 section 9: move to a new local port with a new connection ID.
        A server that sent disable_active_migration gets only the new connection
        ID ("MUST NOT send packets ... from a different local address")."""
        if self.peer_parameters is not None and self.peer_parameters.disable_active_migration:
            self.change_connection_id()
            return None
        # The socket matches the dual-stack one aioquic's connect() opens.
        sock = socket.socket(socket.AF_INET6, socket.SOCK_DGRAM)
        sock.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 0)
        sock.bind(("::", 0, 0, 0))
        self._transport.close()
        await asyncio.get_running_loop().create_datagram_endpoint(lambda: self, sock=sock)
        self.change_connection_id()
        return sock.getsockname()[1]


async def run(directory, target, scenario, ticket_store):
    host, port = target["host"], target.get("port", 443)
    address = target["address"]
    keys = (directory / "session.keys").open("w", encoding="ascii")
    config = QuicConfiguration(is_client=True, alpn_protocols=H3_ALPN, server_name=host,
                               secrets_log_file=keys, max_datagram_size=1350)
    record = {"host": host, "port": port, "address": address, "scenario": scenario,
              "peer": target["peer"], "requests": [], "events": []}
    if target.get("insecure"):
        # Interop test servers whose chain does not verify; no credentials are sent.
        config.verify_mode = ssl.CERT_NONE
    if scenario == "vn":
        # aioquic keeps Initial keys only for the versions it lists; the
        # reserved version gets version 1 keys and no server accepts it.
        config.original_version = RESERVED_VERSION
        config.supported_versions = [RESERVED_VERSION, 0x00000001]
    if scenario == "resume":
        # Without a ticket from the basic connection this is a full handshake.
        config.session_ticket = ticket_store.get(target["name"])
        record["ticket_max_early_data"] = config.session_ticket and \
            config.session_ticket.max_early_data_size

    def store_ticket(ticket):
        if scenario == "basic":
            ticket_store[target["name"]] = ticket

    try:
        async with asyncio.timeout(30):
            async with connect(address, port, configuration=config, create_protocol=Client,
                               session_ticket_handler=store_ticket,
                               wait_connected=scenario != "resume") as client:
                paths = target["paths"]
                if scenario == "resume":
                    # Sent before the handshake completes: 0-RTT when the ticket allows it.
                    tasks = [asyncio.ensure_future(client.request(host, m, p)) for m, p in paths[:1]]
                    record["requests"] += await asyncio.gather(*tasks)
                    record["zero_rtt_accepted"] = getattr(client._quic.tls, "early_data_accepted", None)
                elif scenario == "mobility":
                    record["requests"].append(await client.request(host, *paths[0]))
                    record["events"].append({"rebound_to_port": await client.rebind()})
                    record["requests"].append(await client.request(host, *paths[0]))
                    client.request_key_update()
                    record["events"].append("key_update")
                    record["requests"].append(await client.request(host, *paths[-1]))
                else:
                    for method, path in paths:
                        record["requests"].append(await client.request(host, method, path))
                if scenario == "basic":
                    # Give the server time to send NewSessionTicket.
                    await asyncio.sleep(0.5)
                record["negotiated_version"] = client._quic._version
                record["cipher_suite"] = getattr(client._quic.tls, "key_schedule", None) and \
                    client._quic.tls.key_schedule.cipher_suite
                record["local_cid_length"] = len(client._quic.host_cid)
        record["completed"] = True
    except Exception as error:
        record["completed"] = False
        record["error"] = f"{type(error).__name__}: {error}"
    finally:
        keys.close()
    return record


async def capture_connection(directory, interface, target, scenario, ticket_store):
    directory.mkdir(parents=True)
    pcap = directory / "capture.pcap"
    port = target.get("port", 443)
    dump = subprocess.Popen(
        ["sudo", "-n", "tcpdump", "-i", interface, "-U", "-s", "0", "-Z", os.environ["USER"],
         "-w", str(pcap), f"udp and host {target['address']} and port {port}"],
        stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    try:
        await asyncio.sleep(1.5)
        record = await run(directory, target, scenario, ticket_store)
        await asyncio.sleep(1.5)
    finally:
        subprocess.run(["sudo", "-n", "kill", "-INT", str(dump.pid)], check=False)
        _, errors = dump.communicate(timeout=10)
    record["tcpdump"] = errors.decode(errors="replace").strip().splitlines()[-2:]
    (directory / "connection.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    state = "ok" if record["completed"] else record["error"]
    print(f"{directory.parent.name}/{directory.name}: {state}", flush=True)


async def main_async(args):
    targets = json.loads(args.targets.read_text(encoding="utf-8"))
    ticket_store = {}
    for target in targets:
        target["address"] = socket.getaddrinfo(target["host"], target.get("port", 443),
                                               socket.AF_INET, socket.SOCK_DGRAM)[0][4][0]
        for scenario in target.get("scenarios", ["basic", "resume", "mobility", "vn"]):
            await capture_connection(args.output / target["name"] / scenario, args.interface,
                                     target, scenario, ticket_store)
            await asyncio.sleep(args.pause)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--interface", required=True)
    parser.add_argument("--pause", type=float, default=2.0)
    args = parser.parse_args()
    os.umask(0o077)
    args.output.mkdir(parents=True, exist_ok=False)
    metadata = {"aioquic": aioquic.__version__, "captured_at_ns": time.time_ns(),
                "targets": json.loads(args.targets.read_text(encoding="utf-8"))}
    (args.output / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    asyncio.run(main_async(args))


if __name__ == "__main__":
    signal.signal(signal.SIGINT, signal.default_int_handler)
    main()
