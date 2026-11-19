#!/usr/bin/env python3
"""Capture TLS 1.3 with OpenSSL and a local record-preserving TCP relay."""

import argparse
import asyncio
import json
import os
from pathlib import Path
import subprocess
import time


async def pump(source, dest, from_server, records):
    while True:
        try:
            header = await source.readexactly(5)
        except asyncio.IncompleteReadError as error:
            if error.partial:
                raise ValueError("TLS ended in the middle of a header") from error
            if not dest.is_closing():
                dest.write_eof()
            return
        length = int.from_bytes(header[3:5], "big")
        body = await source.readexactly(length)
        wire = header + body
        records.append({"from_server": from_server, "wire": wire.hex()})
        dest.write(wire)
        await dest.drain()


async def run_client(output, name, host, local_socket):
    records = []
    finished = asyncio.get_running_loop().create_future()

    async def relay(client_read, client_write):
        try:
            if local_socket is not None:
                server_read, server_write = await asyncio.open_unix_connection(local_socket)
            else:
                server_read, server_write = await asyncio.open_connection(host, 443)
            try:
                async with asyncio.TaskGroup() as tasks:
                    tasks.create_task(pump(client_read, server_write, False, records))
                    tasks.create_task(pump(server_read, client_write, True, records))
            finally:
                server_write.close()
                await server_write.wait_closed()
        except Exception as error:
            finished.set_exception(error)
        else:
            finished.set_result(None)
        finally:
            client_write.close()
            await client_write.wait_closed()

    destination = output / name
    destination.mkdir()
    keylog = destination / "session.keys"
    msglog = destination / "messages.txt"
    client_args = ["openssl", "s_client", "-tls1_3", "-servername", host,
                   "-alpn", "http/1.1", "-groups", "X25519", "-ign_eof", "-brief",
                   "-msg", "-msgfile", str(msglog), "-keylogfile", str(keylog)]
    if local_socket is None:
        client_args.extend(["-verify_return_error", "-verify_hostname", host])
    else:
        client_args.extend(["-verify_return_error", "-verify_hostname", host,
                            "-CAfile", str(output / "server.crt")])
    client_env = os.environ.copy()
    client_env["SSLKEYLOGFILE"] = str(keylog)
    listener = await asyncio.start_server(relay, "127.0.0.1", 0)
    returncode = None
    error_message = None
    try:
        async with listener:
            port = listener.sockets[0].getsockname()[1]
            client = await asyncio.create_subprocess_exec(
                *client_args, "-connect", f"127.0.0.1:{port}",
                stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE, env=client_env,
            )
            request = f"GET / HTTP/1.1\r\nHost: {host}\r\nConnection: close\r\n\r\n".encode()
            try:
                async with asyncio.timeout(20):
                    response, info = await client.communicate(request)
                    await finished
                returncode = client.returncode
                (destination / "client.txt").write_bytes(info)
                (destination / "response.http").write_bytes(response)
            finally:
                if client.returncode is None:
                    client.kill()
                    await client.wait()
    except (OSError, TimeoutError, ExceptionGroup) as error:
        error_message = repr(error)
    result = {"host": host, "exit": returncode, "capture_error": error_message, "records": records}
    (destination / "records.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"{name}: {len(records)} records, OpenSSL exit {returncode}, relay error {error_message}")


async def run_capture(output):
    key = output / "server.key"
    certificate = output / "server.crt"
    subprocess.run(["openssl", "req", "-x509", "-newkey", "ec",
                    "-pkeyopt", "ec_paramgen_curve:prime256v1", "-noenc",
                    "-keyout", key, "-out", certificate, "-days", "1",
                    "-subj", "/CN=localhost", "-addext", "subjectAltName=DNS:localhost"],
                   check=True, capture_output=True)
    # The child binds a short path relative to its working directory.
    local_socket = output / "server.sock"
    with (output / "server.log").open("wb") as log:
        server = await asyncio.create_subprocess_exec(
            "openssl", "s_server", "-unix", "server.sock", "-unlink", "-naccept", "1",
            "-www", "-tls1_3", "-alpn", "http/1.1", "-key", key, "-cert", certificate,
            cwd=output, stdout=log, stderr=log,
        )
        try:
            async with asyncio.timeout(5):
                while not local_socket.is_socket():
                    if server.returncode is not None:
                        raise RuntimeError("OpenSSL server exited before listening")
                    await asyncio.sleep(0.01)
            await run_client(output, "localOpenSSL", "localhost", local_socket)
        finally:
            if server.returncode is None:
                server.terminate()
                await server.wait()
    for name, host in [("exampleCom", "example.com"), ("google", "www.google.com")]:
        await run_client(output, name, host, None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    os.umask(0o077)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    metadata = {"openssl": subprocess.check_output(["openssl", "version"], text=True).strip(),
                "captured_at_ns": time.time_ns()}
    (output / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    asyncio.run(run_capture(output))


if __name__ == "__main__":
    main()
