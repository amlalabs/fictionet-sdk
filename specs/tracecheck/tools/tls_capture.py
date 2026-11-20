#!/usr/bin/env python3
"""Capture TLS 1.3 with OpenSSL and a local record-preserving TCP relay.

Without --sites: the fixed local OpenSSL exchange and two public peers, as
before. With --sites FILE: the public scenarios below for each listed site.
Each FILE line is `name host [scenario,scenario,...]`; without a scenario list
a site gets DEFAULT_SCENARIOS. Every capture keeps the relay's TLS records, the
client's key log (SSLKEYLOGFILE) and the HTTP/1.1 requests it sent.
"""

import argparse
import asyncio
import json
import os
from pathlib import Path
import subprocess
import time


NOT_FOUND_PATH = "/fictionet-trace-check-not-found"


def request(method, host, path, close, extra=()):
    lines = [f"{method} {path} HTTP/1.1", f"Host: {host}", "User-Agent: fictionet-tracecheck/1",
             "Accept: */*", *extra]
    if close:
        lines.append("Connection: close")
    return ("\r\n".join(lines) + "\r\n\r\n").encode()


def scenario(name, host):
    """The OpenSSL options and the stdin script of one scenario.

    The script is a list of ("send", bytes) and ("wait", seconds). Requests are
    sent one at a time (no pipelining), the last with Connection: close."""
    base = {"alpn": "http/1.1", "groups": "X25519", "ciphersuites": None,
            "verify_hostname": host, "sess_out": False, "sess_in": False}
    if name == "keep":
        return dict(base, sess_out=True), [
            ("send", request("HEAD", host, "/", False)), ("wait", 1.5),
            ("send", request("GET", host, NOT_FOUND_PATH, True))]
    if name == "hrr":
        # RFC 8446 4.1.4: offer a key share only for a group the peer is
        # unlikely to support, with X25519 also listed in supported_groups.
        return dict(base, groups="ffdhe2048:X25519"), [
            ("send", request("HEAD", host, "/", True))]
    if name == "resume":
        return dict(base, sess_in=True), [("send", request("HEAD", host, "/", True))]
    if name == "keyupdate":
        # s_client's "K" command: KeyUpdate with update_requested (RFC 8446 4.6.3).
        return base, [("wait", 1.0), ("send", b"K\n"), ("wait", 1.0),
                      ("send", request("HEAD", host, "/", True))]
    if name == "h2":
        return dict(base, alpn="h2"), [("wait", 1.5)]
    if name == "badsuite":
        # Only a cipher suite servers rarely enable: expect a handshake alert.
        return dict(base, ciphersuites="TLS_AES_128_CCM_8_SHA256"), [("wait", 2.0)]
    if name == "badname":
        # The client rejects the certificate for another name and sends an alert.
        return dict(base, verify_hostname="fictionet-mismatch.invalid"), [("wait", 2.0)]
    if name == "expect":
        body = b"fictionet=1"
        head = request("POST", host, "/post", True,
                       ("Content-Type: application/x-www-form-urlencoded",
                        f"Content-Length: {len(body)}", "Expect: 100-continue"))
        return base, [("send", head), ("wait", 2.0), ("send", body)]
    raise ValueError(f"unknown scenario {name}")


DEFAULT_SCENARIOS = ["keep", "hrr", "resume", "keyupdate", "h2"]


async def pump(source, dest, from_server, records):
    """Forward whole TLS records, keeping each one. A peer that has gone away
    no longer receives, but what the other side still sends is kept."""
    writable = True
    while True:
        try:
            header = await source.readexactly(5)
        except asyncio.IncompleteReadError as error:
            if error.partial:
                raise ValueError("TLS ended in the middle of a header") from error
            records.append({"from_server": from_server, "eof": True})
            if writable and not dest.is_closing():
                try:
                    dest.write_eof()
                except OSError:
                    pass
            return
        except ConnectionResetError:
            records.append({"from_server": from_server, "reset": True})
            return
        length = int.from_bytes(header[3:5], "big")
        body = await source.readexactly(length)
        wire = header + body
        records.append({"from_server": from_server, "wire": wire.hex()})
        if writable:
            try:
                dest.write(wire)
                await dest.drain()
            except (ConnectionError, OSError):
                writable = False


async def feed(client, script):
    for action, value in script:
        if client.returncode is not None:
            return
        if action == "send":
            client.stdin.write(value)
            await client.stdin.drain()
        else:
            await asyncio.sleep(value)


async def run_client(output, name, host, local_socket, options=None, script=None, session=None):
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
                try:
                    await server_write.wait_closed()
                except OSError:
                    pass
        except Exception as error:
            finished.set_exception(error)
        else:
            finished.set_result(None)
        finally:
            client_write.close()
            try:
                await client_write.wait_closed()
            except OSError:
                pass

    destination = output / name
    destination.mkdir()
    keylog = destination / "session.keys"
    msglog = destination / "messages.txt"
    legacy = options is None
    if legacy:
        options = {"alpn": "http/1.1", "groups": "X25519", "ciphersuites": None,
                   "verify_hostname": host, "sess_out": False, "sess_in": False}
    client_args = ["openssl", "s_client", "-tls1_3", "-servername", host,
                   "-alpn", options["alpn"], "-groups", options["groups"], "-brief",
                   "-msg", "-msgfile", str(msglog), "-keylogfile", str(keylog),
                   "-verify_return_error", "-verify_hostname", options["verify_hostname"]]
    if legacy:
        client_args.append("-ign_eof")
    if options["ciphersuites"]:
        client_args.extend(["-ciphersuites", options["ciphersuites"]])
    if options["sess_out"]:
        client_args.extend(["-sess_out", str(session)])
    if options["sess_in"]:
        client_args.extend(["-sess_in", str(session)])
    if local_socket is not None:
        client_args.extend(["-CAfile", str(output / "server.crt")])
    client_env = os.environ.copy()
    client_env["SSLKEYLOGFILE"] = str(keylog)
    listener = await asyncio.start_server(relay, "127.0.0.1", 0)
    returncode = None
    error_message = None
    sent = []
    try:
        async with listener:
            port = listener.sockets[0].getsockname()[1]
            client = await asyncio.create_subprocess_exec(
                *client_args, "-connect", f"127.0.0.1:{port}",
                stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.PIPE, env=client_env,
            )
            try:
                if legacy:
                    data = f"GET / HTTP/1.1\r\nHost: {host}\r\nConnection: close\r\n\r\n".encode()
                    sent.append(data.decode("latin-1"))
                    async with asyncio.timeout(20):
                        response, info = await client.communicate(data)
                        await finished
                else:
                    sent.extend(v.decode("latin-1") for a, v in script if a == "send")
                    reading = asyncio.gather(client.stdout.read(), client.stderr.read())
                    async with asyncio.timeout(30):
                        await feed(client, script)
                        # Wait for the server to close; then end stdin, which
                        # makes s_client send close_notify if it has not.
                        try:
                            async with asyncio.timeout(12):
                                await client.wait()
                        except TimeoutError:
                            pass
                        if client.returncode is None:
                            client.stdin.close()
                        response, info = await reading
                        await client.wait()
                        await finished
                returncode = client.returncode
                (destination / "client.txt").write_bytes(info)
                (destination / "response.http").write_bytes(response)
            finally:
                if client.returncode is None:
                    client.kill()
                    await client.wait()
    except (OSError, TimeoutError, ExceptionGroup, ValueError) as error:
        error_message = repr(error)
    result = {"host": host, "exit": returncode, "capture_error": error_message,
              "options": options, "sent": sent, "records": records}
    (destination / "records.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"{name}: {len(records)} records, OpenSSL exit {returncode}, relay error {error_message}",
          flush=True)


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


def read_sites(path):
    sites = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = line.split()
        names = fields[2].split(",") if len(fields) > 2 else DEFAULT_SCENARIOS
        sites.append((fields[0], fields[1], names))
    return sites


async def run_public(output, sites):
    """One site at a time, its scenarios in order, a pause between connections."""
    for site, host, names in sites:
        session = output / f"{site}.session"
        for name in names:
            options, script = scenario(name, host)
            if options["sess_in"] and not session.exists():
                print(f"{site}{name.capitalize()}: no session from the keep scenario", flush=True)
                continue
            await run_client(output, site + name[0].upper() + name[1:], host, None,
                             options, script, session)
            await asyncio.sleep(1.0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--sites", type=Path)
    args = parser.parse_args()
    os.umask(0o077)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    metadata = {"openssl": subprocess.check_output(["openssl", "version"], text=True).strip(),
                "captured_at_ns": time.time_ns()}
    (output / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    if args.sites:
        asyncio.run(run_public(output, read_sites(args.sites)))
    else:
        asyncio.run(run_capture(output))


if __name__ == "__main__":
    main()
