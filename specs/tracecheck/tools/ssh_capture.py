#!/usr/bin/env python3
"""Capture the plaintext SSH key exchange with public servers.

`capture` runs the OpenSSH client against each host in a list while tcpdump
records the connection. The client reaches the server through `relay`, its
ProxyCommand. The relay forwards both directions until each side's first
SSH_MSG_NEWKEYS and then closes the connection, so nothing after the key
exchange is sent: no SERVICE_REQUEST, no user name and no authentication.
The relay also records the bytes it forwarded, which `ssh_to_lean.py`
compares with its reassembly of the pcap.

Each host gets the client's default proposal first. The others restrict the
client to one key exchange method, and run only when the server's KEXINIT
lists that method and the default did not already choose it.
"""

import argparse
import json
import os
from pathlib import Path
import select
import socket
import subprocess
import sys
import time

KEX_CONFIGS = [
    ("curve25519", ["KexAlgorithms=curve25519-sha256"], "curve25519-sha256"),
    ("sntrup", ["KexAlgorithms=sntrup761x25519-sha512@openssh.com"],
     "sntrup761x25519-sha512@openssh.com"),
    ("mlkem", ["KexAlgorithms=mlkem768x25519-sha256"], "mlkem768x25519-sha256"),
    ("ecdh256", ["KexAlgorithms=ecdh-sha2-nistp256"], "ecdh-sha2-nistp256"),
    ("dh14sha1", ["KexAlgorithms=diffie-hellman-group14-sha1", "HostKeyAlgorithms=ssh-rsa"],
     "diffie-hellman-group14-sha1"),
    ("dh14sha256", ["KexAlgorithms=diffie-hellman-group14-sha256"], "diffie-hellman-group14-sha256"),
]


class Stream:
    """The plaintext packets of one direction, through its first NEWKEYS."""

    def __init__(self, server):
        self.server = server
        self.buf = b""
        self.ident_done = False
        self.newkeys_end = None  # offset just past the first NEWKEYS packet
        self.kexinit = None

    def feed(self, data):
        start = len(self.buf)
        self.buf += data
        self.scan()
        return start

    def scan(self):
        if self.newkeys_end is not None:
            return
        pos = 0
        if not self.ident_done:
            # The server may send other lines before its identification.
            while True:
                nl = self.buf.find(b"\n", pos)
                if nl < 0:
                    return
                line = self.buf[pos:nl + 1]
                pos = nl + 1
                if line.startswith(b"SSH-"):
                    self.ident_done = True
                    self.ident_end = pos
                    break
        pos = self.ident_end
        while pos + 5 <= len(self.buf):
            length = int.from_bytes(self.buf[pos:pos + 4], "big")
            end = pos + 4 + length
            if length > 35000 or end > len(self.buf):
                return
            msg = self.buf[pos + 5] if length > 1 else None
            if msg == 20 and self.kexinit is None:
                pad = self.buf[pos + 4]
                self.kexinit = self.buf[pos + 5:end - pad]
            if msg == 21:
                self.newkeys_end = end
                return
            pos = end


def relay(host, port, log):
    sock = socket.create_connection((host, port), timeout=15)
    sock.setblocking(False)
    client = Stream(False)
    server = Stream(True)
    stdin = sys.stdin.buffer.raw
    stdout = sys.stdout.buffer.raw
    sent = 0  # client bytes forwarded
    deadline = time.time() + 30
    client_open = True
    while time.time() < deadline:
        if client.newkeys_end is not None and server.newkeys_end is not None:
            break
        rlist = [sock] + ([stdin] if client_open and client.newkeys_end is None else [])
        ready, _, _ = select.select(rlist, [], [], 1.0)
        if stdin in ready:
            data = os.read(stdin.fileno(), 65536)
            if not data:
                client_open = False
            else:
                client.feed(data)
                limit = client.newkeys_end if client.newkeys_end is not None else len(client.buf)
                if limit > sent:
                    sock.sendall(client.buf[sent:limit])
                    sent = limit
        if sock in ready:
            try:
                data = sock.recv(65536)
            except BlockingIOError:
                data = None
            if data == b"":
                break
            if data:
                server.feed(data)
                stdout.write(data)
    sock.close()
    Path(log).write_text(json.dumps({
        "client": client.buf[:sent].hex(),
        "server": server.buf.hex(),
        "client_newkeys": client.newkeys_end,
        "server_newkeys": server.newkeys_end,
    }))


def name_list(payload, index):
    pos = 17
    for _ in range(index):
        pos += 4 + int.from_bytes(payload[pos:pos + 4], "big")
    n = int.from_bytes(payload[pos:pos + 4], "big")
    return payload[pos + 4:pos + 4 + n].decode().split(",")


def run_one(args, label, host, ip, port, options, out):
    stem = out / f"{label}"
    log = stem.with_suffix(".relay.json")
    pcap = stem.with_suffix(".pcap")
    dump = subprocess.Popen(
        ["sudo", "tcpdump", "-i", args.iface, "-s", "0", "-U", "-w", str(pcap),
         f"host {ip} and tcp port {port}"],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    time.sleep(1.5)
    relay_cmd = f"python3 -I {Path(__file__).resolve()} relay {ip} {port} {log}"
    known = out / "known_hosts"
    cmd = [args.ssh, "-F", "/dev/null", "-o", "BatchMode=yes",
           "-o", "StrictHostKeyChecking=no", "-o", f"UserKnownHostsFile={known}",
           "-o", "GlobalKnownHostsFile=/dev/null", "-o", "IdentitiesOnly=yes",
           "-o", "IdentityFile=none", "-o", "ConnectTimeout=15",
           "-o", f"ProxyCommand={relay_cmd}", "-o", f"HostKeyAlias={host}"]
    for o in options:
        cmd += ["-o", o]
    cmd += ["-p", str(port), f"nobody@{host}", "true"]
    result = subprocess.run(cmd, capture_output=True, timeout=60)
    time.sleep(1.5)
    subprocess.run(["sudo", "kill", "-INT", str(dump.pid)])
    dump.wait(timeout=10)
    meta = {"label": label, "host": host, "ip": ip, "port": port, "options": options,
            "ssh_stderr": result.stderr.decode(errors="replace")[-2000:]}
    (stem.with_suffix(".meta.json")).write_text(json.dumps(meta, indent=1))
    try:
        return json.loads(log.read_text())
    except FileNotFoundError:
        return None


def capture(args):
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    for line in Path(args.hosts).read_text().splitlines():
        line = line.split("#")[0].strip()
        if not line:
            continue
        name, host, port = line.split()
        port = int(port)
        try:
            ip = socket.getaddrinfo(host, port, socket.AF_INET, socket.SOCK_STREAM)[0][4][0]
        except OSError as e:
            print(f"{name}: resolve failed: {e}", flush=True)
            continue
        if args.configs:
            # A later pass: reuse the default capture already in --out.
            try:
                rec = json.loads((out / f"{name}-default.relay.json").read_text())
            except FileNotFoundError:
                rec = None
        else:
            rec = run_one(args, f"{name}-default", host, ip, port, [], out)
        if not rec or rec["server_newkeys"] is None or rec["client_newkeys"] is None:
            print(f"{name}: default exchange incomplete", flush=True)
            continue
        server = Stream(True)
        server.feed(bytes.fromhex(rec["server"]))
        client = Stream(False)
        client.feed(bytes.fromhex(rec["client"]))
        kex = name_list(server.kexinit, 0)
        hostkeys = name_list(server.kexinit, 1)
        chosen = next((k for k in name_list(client.kexinit, 0) if k in kex), None)
        print(f"{name}: default chose {chosen}; server kex {kex}", flush=True)
        for label, options, method in KEX_CONFIGS:
            if method not in kex or method == chosen:
                continue
            if args.configs and label not in args.configs:
                continue
            if label == "dh14sha1" and "ssh-rsa" not in hostkeys:
                continue
            time.sleep(3)
            rec = run_one(args, f"{name}-{label}", host, ip, port, options, out)
            ok = rec and rec["server_newkeys"] is not None and rec["client_newkeys"] is not None
            print(f"{name}: {label} {'complete' if ok else 'incomplete'}", flush=True)
        time.sleep(2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("relay")
    r.add_argument("host")
    r.add_argument("port", type=int)
    r.add_argument("log")
    c = sub.add_parser("capture")
    c.add_argument("--ssh", required=True)
    c.add_argument("--hosts", required=True)
    c.add_argument("--out", required=True)
    c.add_argument("--iface", required=True)
    c.add_argument("--configs", nargs="*", help="run only these configurations")
    args = parser.parse_args()
    if args.cmd == "relay":
        relay(args.host, args.port, args.log)
    else:
        capture(args)


if __name__ == "__main__":
    main()
