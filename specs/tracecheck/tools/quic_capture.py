#!/usr/bin/env python3
"""Capture authenticated QUIC payloads at a local HTTP/3 server."""

import argparse
import asyncio
from contextvars import ContextVar
import json
import os
from pathlib import Path
import subprocess
import time
from unittest.mock import patch

import aioquic
from aioquic.asyncio import QuicConnectionProtocol, connect, serve
from aioquic.h3.connection import H3_ALPN, H3Connection
from aioquic.h3.events import DataReceived, HeadersReceived
from aioquic.quic.configuration import QuicConfiguration
from aioquic.quic.crypto import CryptoPair
from aioquic.quic.events import ProtocolNegotiated
from aioquic.quic.logger import QuicLogger
from aioquic.quic.packet import QuicProtocolVersion


active_tap = ContextVar("active_tap", default=None)
encrypt = CryptoPair.encrypt_packet
decrypt = CryptoPair.decrypt_packet


class Tap:
    def __init__(self):
        self.packets = []
        self.datagrams = []

    def packet(self, from_server, header, payload, pn, wire):
        self.packets.append(dict(from_server=from_server, header=header.hex(),
                                 payload=payload.hex(), number=pn, wire=wire.hex()))


def encrypt_packet(keys, header, payload, pn):
    wire = encrypt(keys, header, payload, pn)
    if (tap := active_tap.get()) is not None:
        tap.packet(True, header, payload, pn, wire)
    return wire


def decrypt_packet(keys, wire, offset, expected):
    header, payload, pn = decrypt(keys, wire, offset, expected)
    if (tap := active_tap.get()) is not None:
        tap.packet(False, header, payload, pn, wire)
    return header, payload, pn


class Server(QuicConnectionProtocol):
    def __init__(self, *args, tap, **kwargs):
        super().__init__(*args, **kwargs)
        self.tap = tap
        self.http = None

    def datagram_received(self, data, addr):
        self.tap.datagrams.append(data.hex())
        active = active_tap.set(self.tap)
        try:
            super().datagram_received(data, addr)
        finally:
            active_tap.reset(active)

    def transmit(self):
        active = active_tap.set(self.tap)
        try:
            super().transmit()
        finally:
            active_tap.reset(active)

    def quic_event_received(self, event):
        if isinstance(event, ProtocolNegotiated):
            self.http = H3Connection(self._quic)
        if self.http is not None:
            for message in self.http.handle_event(event):
                if isinstance(message, HeadersReceived):
                    method = dict(message.headers)[b":method"]
                    body = b"trace\n" if method != b"HEAD" else b""
                    self.http.send_headers(
                        message.stream_id, [(b":status", b"200"), (b"content-type", b"text/plain")],
                        end_stream=not body)
                    if body:
                        self.http.send_data(message.stream_id, body, end_stream=True)


class Client(QuicConnectionProtocol):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.http = H3Connection(self._quic)
        self.responses = {}

    def quic_event_received(self, event):
        for message in self.http.handle_event(event):
            future, body = self.responses[message.stream_id]
            if isinstance(message, DataReceived):
                body.extend(message.data)
            if message.stream_ended:
                future.set_result(bytes(body))

    async def request(self, method):
        stream = self._quic.get_next_available_stream_id()
        future = asyncio.get_running_loop().create_future()
        self.responses[stream] = (future, bytearray())
        self.http.send_headers(stream, [(b":method", method), (b":scheme", b"https"),
                                        (b":authority", b"localhost"), (b":path", b"/")],
                               end_stream=True)
        self.transmit()
        return await future


async def connection(output, use_curl):
    tap = Tap()
    version = [QuicProtocolVersion.VERSION_1]
    logger = QuicLogger()
    with (output / "server.keys").open("w", encoding="ascii") as keys:
        config = QuicConfiguration(is_client=False, alpn_protocols=H3_ALPN,
                                   supported_versions=version, quic_logger=logger, secrets_log_file=keys)
        config.load_cert_chain(output.parent / "server.crt", output.parent / "server.key")
        with (patch.object(CryptoPair, "encrypt_packet", encrypt_packet),
              patch.object(CryptoPair, "decrypt_packet", decrypt_packet)):
            server = await serve("127.0.0.1", 0, configuration=config,
                                 create_protocol=lambda *a, **kw: Server(*a, **kw, tap=tap))
            port = server._transport.get_extra_info("sockname")[1]
            try:
                async with asyncio.timeout(15):
                    if use_curl:
                        url = f"https://localhost:{port}/"
                        env = dict(os.environ, SSLKEYLOGFILE=str(output / "client.keys"))
                        client = await asyncio.create_subprocess_exec(
                            "curl", "--noproxy", "*", "--http3-only", "--silent", "--show-error",
                            "--cacert", str(output.parent / "server.crt"),
                            "--resolve", f"localhost:{port}:127.0.0.1", url,
                            stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE, env=env)
                        try:
                            content, errors = await client.communicate()
                            (output / "curl.txt").write_bytes(errors)
                            if client.returncode != 0 or content != b"trace\n":
                                raise ValueError(f"curl did not complete HTTP/3: {client.returncode}")
                        finally:
                            if client.returncode is None:
                                client.kill()
                                await client.wait()
                    else:
                        with (output / "client.keys").open("w", encoding="ascii") as client_keys:
                            cfg = QuicConfiguration(is_client=True, alpn_protocols=H3_ALPN,
                                                    server_name="localhost", supported_versions=version,
                                                    secrets_log_file=client_keys,
                                                    cafile=str(output.parent / "server.crt"))
                            async with connect("127.0.0.1", port, configuration=cfg,
                                               create_protocol=Client) as client:
                                if await client.request(b"GET") != b"trace\n":
                                    raise ValueError("unexpected GET response")
                                if await client.request(b"HEAD") != b"":
                                    raise ValueError("unexpected HEAD response")
            finally:
                server.close()
                capture = {"packets": tap.packets, "client_datagrams": tap.datagrams}
                (output / "packets.json").write_text(json.dumps(capture, indent=2) + "\n", encoding="utf-8")
                (output / "server.qlog").write_text(json.dumps(logger.to_dict()) + "\n", encoding="utf-8")
    print(f"{output.name}: {len(tap.packets)} authenticated QUIC packet payloads")


async def capture(output):
    subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-noenc",
                    "-pkeyopt", "ec_paramgen_curve:prime256v1", "-days", "1",
                    "-keyout", output / "server.key", "-out", output / "server.crt",
                    "-subj", "/CN=localhost", "-addext", "subjectAltName=DNS:localhost"],
                   check=True, capture_output=True)
    for name, curl in [("aioquic", False), ("curl", True)]:
        directory = output / name
        directory.mkdir()
        await connection(directory, curl)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    os.umask(0o077)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    metadata = {"aioquic": aioquic.__version__, "captured_at_ns": time.time_ns(),
                "curl": subprocess.check_output(["curl", "--version"], text=True).splitlines()[0]}
    (output / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    asyncio.run(capture(output))


if __name__ == "__main__":
    main()
