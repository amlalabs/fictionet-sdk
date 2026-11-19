#!/usr/bin/env python3
"""Capture DHCPv4 exchanges between real servers and clients.

Each scenario gets its own pair of network namespaces joined by a veth pair:
the server's end has 192.0.2.1/24 (198.51.100.1/24 for the second half of
the NAK scenario), the client's end starts unconfigured with MAC
02:00:00:00:<n>:02. tcpdump records the server's end. Run as a user with
passwordless sudo; namespaces, daemons and tcpdump run under sudo and are
stopped by the PIDs this script started.

Servers: dnsmasq, ISC Kea, BusyBox udhcpd, ISC dhcpd.
Clients: BusyBox udhcpc, ISC dhclient, dhcpcd.

Scenarios:
  lease    DISCOVER, OFFER, REQUEST, ACK, renewing REQUEST and ACK, RELEASE
  rebind   as lease, but the client's unicast to the server is dropped at the
           client's egress, so after T2 it broadcasts a rebinding REQUEST
  nak      the client binds, the server moves to 198.51.100.0/24 and the
           client's INIT-REBOOT REQUEST for its old address is answered
  decline  the server's end also holds the only pool address, so the client's
           ARP probe finds it in use and the client sends DHCPDECLINE
  inform   the client has 192.0.2.77/24 and sends DHCPINFORM

Lease 120 s, T1 60 s, T2 105 s where the server lets us set them.
"""

import argparse
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time

BIN = Path.home() / "tracecheck-ssh-dhcp" / "bin"


def sh(*cmd, check=True):
    return subprocess.run(["sudo", *map(str, cmd)], check=check, capture_output=True)


def popen(ns, cmd, log):
    f = open(log, "ab")
    return subprocess.Popen(["sudo", "ip", "netns", "exec", ns, *map(str, cmd)],
                            stdout=f, stderr=subprocess.STDOUT, start_new_session=True)


def stop(p):
    if p is None or p.poll() is not None:
        return
    # sudo forwards the signal to the command it runs.
    subprocess.run(["sudo", "kill", "-TERM", str(p.pid)])
    try:
        p.wait(timeout=10)
    except subprocess.TimeoutExpired:
        subprocess.run(["sudo", "kill", "-KILL", str(p.pid)])
        p.wait(timeout=10)


def ns_pids(ns):
    """Processes in a namespace this script created: all of them are ours."""
    out = sh("ip", "netns", "pids", ns, check=False).stdout.decode()
    return [int(x) for x in out.split()]


def signal_client(ns, sig):
    for pid in ns_pids(ns):
        try:
            comm = Path(f"/proc/{pid}/comm").read_text().strip()
        except OSError:
            continue
        if comm in ("udhcpc", "busybox"):
            subprocess.run(["sudo", "kill", f"-{sig}", str(pid)])


class Link:
    def __init__(self, n):
        self.n = n
        self.srv = f"tcs{n}"
        self.cli = f"tcc{n}"
        self.sif = f"s{n}"
        self.cif = f"c{n}"
        self.mac = f"02:00:00:00:{n:02x}:02"

    def up(self, server_addr="192.0.2.1/24"):
        for ns in (self.srv, self.cli):
            sh("ip", "netns", "add", ns)
            sh("ip", "-n", ns, "link", "set", "lo", "up")
        sh("ip", "link", "add", f"tv{self.n}a", "type", "veth", "peer", "name", f"tv{self.n}b")
        sh("ip", "link", "set", f"tv{self.n}a", "netns", self.srv)
        sh("ip", "link", "set", f"tv{self.n}b", "netns", self.cli)
        sh("ip", "-n", self.srv, "link", "set", f"tv{self.n}a", "name", self.sif)
        sh("ip", "-n", self.cli, "link", "set", f"tv{self.n}b", "name", self.cif)
        sh("ip", "-n", self.srv, "link", "set", self.sif, "address", f"02:00:00:00:{self.n:02x}:01")
        sh("ip", "-n", self.cli, "link", "set", self.cif, "address", self.mac)
        sh("ip", "-n", self.srv, "addr", "add", server_addr, "dev", self.sif)
        sh("ip", "-n", self.srv, "link", "set", self.sif, "up")
        sh("ip", "-n", self.cli, "link", "set", self.cif, "up")

    def readdress(self, old, new):
        sh("ip", "-n", self.srv, "addr", "del", old, "dev", self.sif)
        sh("ip", "-n", self.srv, "addr", "add", new, "dev", self.sif)

    def down(self):
        for ns in (self.srv, self.cli):
            for pid in ns_pids(ns):
                sh("kill", "-KILL", pid, check=False)
        sh("rm", "-f", f"/var/lib/dhcpcd/{self.cif}.lease", f"/var/lib/dhcpcd/{self.cif}.lease6",
           check=False)
        sh("ip", "netns", "del", self.srv, check=False)
        sh("ip", "netns", "del", self.cli, check=False)


# ---- servers ---------------------------------------------------------------

def subnet_of(prefix):
    return {"192.0.2": ("192.0.2.0", "192.0.2.1"), "198.51.100": ("198.51.100.0", "198.51.100.1")}[prefix]


def server_cmd(kind, link, d, prefix, pool):
    net, gw = subnet_of(prefix)
    lo, hi = (f"{prefix}.{pool[0]}", f"{prefix}.{pool[1]}")
    if kind == "dnsmasq":
        return ["dnsmasq", "--no-daemon", "--conf-file=/dev/null", f"--interface={link.sif}",
                "--bind-interfaces", "--port=0", f"--dhcp-range={lo},{hi},255.255.255.0,2m",
                f"--dhcp-option=3,{gw}", "--dhcp-authoritative", "--no-ping",
                f"--dhcp-leasefile={d}/dnsmasq.leases", f"--pid-file={d}/dnsmasq.pid", "--log-dhcp"]
    if kind == "kea":
        conf = {"Dhcp4": {
            "interfaces-config": {"interfaces": [link.sif], "dhcp-socket-type": "raw"},
            "lease-database": {"type": "memfile", "persist": False},
            "valid-lifetime": 120, "renew-timer": 60, "rebind-timer": 105,
            "authoritative": True,
            "subnet4": [{"id": 1, "subnet": f"{net}/24", "pools": [{"pool": f"{lo} - {hi}"}],
                         "option-data": [{"name": "routers", "data": gw}]}],
            "loggers": [{"name": "kea-dhcp4", "output_options": [{"output": "stdout"}],
                         "severity": "INFO"}]}}
        (d / "kea.json").write_text(json.dumps(conf, indent=1))
        return ["env", f"KEA_PIDFILE_DIR={d}", f"KEA_LOCKFILE_DIR={d}",
                BIN / "kea-dhcp4", "-c", d / "kea.json"]
    if kind == "udhcpd":
        (d / "udhcpd.conf").write_text(
            f"start {lo}\nend {hi}\ninterface {link.sif}\nlease_file {d}/udhcpd.leases\n"
            f"pidfile {d}/udhcpd.pid\nmin_lease 60\nopt subnet 255.255.255.0\n"
            f"opt router {gw}\nopt lease 120\n")
        (d / "udhcpd.leases").touch()
        return ["busybox", "udhcpd", "-f", d / "udhcpd.conf"]
    if kind == "iscdhcpd":
        (d / "dhcpd.conf").write_text(
            "authoritative;\ndefault-lease-time 120;\nmax-lease-time 120;\nping-check false;\n"
            f"subnet {net} netmask 255.255.255.0 {{\n  range {lo} {hi};\n"
            f"  option routers {gw};\n  option subnet-mask 255.255.255.0;\n}}\n")
        (d / "dhcpd.leases").touch()
        return [BIN / "dhcpd", "-4", "-f", "-d", "-cf", d / "dhcpd.conf", "-lf", d / "dhcpd.leases",
                "--no-pid", link.sif]
    raise ValueError(kind)


# ---- clients ---------------------------------------------------------------

SCRIPT = """#!/bin/sh
# Configure the leased address so renewals and releases leave from it.
case "$1$reason" in
  bound|renew|BOUND|RENEW|REBIND|REBOOT)
    a="${ip:-$new_ip_address}"; m="${mask:-24}"
    ip addr flush dev "$interface"; ip addr add "$a/$m" dev "$interface" ;;
  deconfig|EXPIRE|FAIL|RELEASE|STOP|nak)
    ip addr flush dev "$interface" ;;
esac
exit 0
"""


class Client:
    def __init__(self, kind, link, d):
        self.kind, self.link, self.d = kind, link, d
        self.proc = None
        self.script = d / "client-script"
        self.script.write_text(SCRIPT)
        self.script.chmod(0o755)
        if kind == "dhclient":
            (d / "dhclient.conf").write_text("send dhcp-client-identifier = hardware;\n")
            (d / "dhclient.leases").touch()
        if kind == "dhcpcd":
            (d / "dhcpcd.conf").write_text(
                "clientid\nnoipv6rs\nnoipv4ll\noption subnet_mask, routers\n"
                "require dhcp_server_identifier\n")

    def start(self, arp_check=False, inform=None):
        L, d = self.link, self.d
        if self.kind == "udhcpc":
            cmd = ["busybox", "udhcpc", "-f", "-i", L.cif, "-s", self.script, "-t", "5",
                   "-T", "2", "-A", "3"] + (["-a1000"] if arp_check else [])
        elif self.kind == "dhclient":
            cmd = [BIN / "dhclient", "-4", "-d", "-v", "-cf", d / "dhclient.conf", "-sf",
                   self.script, "-lf", d / "dhclient.leases", "-pf", d / "dhclient.pid", L.cif]
        else:
            cmd = ["dhcpcd", "-4", "-B", "-d", "-f", d / "dhcpcd.conf", "-c", "/bin/true"]
            if inform:
                cmd += ["-s", inform]
            if not arp_check:
                cmd += ["-A"]
            cmd += [L.cif]
        self.proc = popen(L.cli, cmd, d / f"{self.kind}.log")

    def renew(self):
        """Force a renewal where the client supports it; else wait for T1."""
        if self.kind == "udhcpc":
            signal_client(self.link.cli, "USR1")
            time.sleep(3)
        else:
            time.sleep(66)

    def release(self):
        L, d = self.link, self.d
        if self.kind == "udhcpc":
            signal_client(self.link.cli, "USR2")
            time.sleep(2)
            stop(self.proc)
        elif self.kind == "dhclient":
            stop(self.proc)
            r = popen(L.cli, [BIN / "dhclient", "-4", "-r", "-v", "-cf", d / "dhclient.conf",
                              "-sf", self.script, "-lf", d / "dhclient.leases",
                              "-pf", d / "dhclient.pid", L.cif], d / "dhclient-release.log")
            r.wait(timeout=30)
        else:
            r = popen(L.cli, ["dhcpcd", "-4", "-k", "-f", d / "dhcpcd.conf", L.cif],
                      d / "dhcpcd-release.log")
            r.wait(timeout=30)
            time.sleep(2)
            stop(self.proc)

    def halt(self):
        """Stop without releasing, keeping the lease for an INIT-REBOOT."""
        if self.kind == "dhcpcd":
            r = popen(self.link.cli, ["dhcpcd", "-4", "-x", "-f", self.d / "dhcpcd.conf",
                                      self.link.cif], self.d / "dhcpcd-exit.log")
            r.wait(timeout=30)
            time.sleep(2)
        stop(self.proc)
        sh("ip", "-n", self.link.cli, "addr", "flush", "dev", self.link.cif, check=False)


def wait_bound(link, timeout=40):
    end = time.time() + timeout
    while time.time() < end:
        out = sh("ip", "-n", link.cli, "-4", "-o", "addr", "show", "dev", link.cif).stdout
        if b"inet " in out:
            return True
        time.sleep(1)
    return False


def run(scenario, server, client, n, root):
    name = f"{server}-{client}-{scenario}"
    d = root / name
    if d.exists():
        shutil.rmtree(d)
    d.mkdir(parents=True)
    link = Link(n)
    link.down()
    procs = []
    notes = []
    try:
        pool = (100, 100) if scenario == "decline" else (100, 150)
        link.up()
        if scenario == "decline":
            sh("ip", "-n", link.srv, "addr", "add", "192.0.2.100/24", "dev", link.sif)
        dump = popen(link.srv, ["tcpdump", "-i", link.sif, "-s", "0", "-U", "-w", d / "capture.pcap",
                                "udp port 67 or udp port 68"], d / "tcpdump.log")
        procs.append(dump)
        time.sleep(1.5)
        srv = popen(link.srv, server_cmd(server, link, d, "192.0.2", pool), d / f"{server}.log")
        procs.append(srv)
        time.sleep(2)
        c = Client(client, link, d)
        if scenario == "inform":
            if client != "dhcpcd":
                raise ValueError("only dhcpcd sends DHCPINFORM")
            sh("ip", "-n", link.cli, "addr", "add", "192.0.2.77/24", "dev", link.cif)
            c.start(inform="192.0.2.77/24")
            time.sleep(12)
            c.halt()
        elif scenario == "decline":
            c.start(arp_check=True)
            time.sleep(25)
            c.halt()
        else:
            c.start()
            notes.append(f"bound: {wait_bound(link)}")
            if scenario == "rebind":
                rules = d / "drop.nft"
                rules.write_text("table inet tc {\n  chain out {\n"
                                 "    type filter hook output priority 0;\n"
                                 "    ip daddr 192.0.2.1 udp dport 67 drop\n  }\n}\n")
                sh("ip", "netns", "exec", link.cli, "nft", "-f", rules)
                time.sleep(115)
                sh("ip", "netns", "exec", link.cli, "nft", "delete", "table", "inet", "tc")
                c.release()
            elif scenario == "nak":
                c.halt()
                stop(srv)
                link.readdress("192.0.2.1/24", "198.51.100.1/24")
                # The first server ran as root and owns its files; start afresh.
                d2 = d / "renumbered"
                d2.mkdir()
                srv = popen(link.srv, server_cmd(server, link, d2, "198.51.100", pool),
                            d2 / f"{server}.log")
                procs.append(srv)
                time.sleep(2)
                c.start()
                time.sleep(15)
                c.halt()
            else:
                c.renew()
                c.release()
        time.sleep(1)
    finally:
        for p in reversed(procs):
            stop(p)
        link.down()
    meta = {"scenario": scenario, "server": server, "client": client, "clientMac": link.mac,
            "notes": notes}
    (d / "meta.json").write_text(json.dumps(meta, indent=1))
    print(name, notes, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out")
    parser.add_argument("--only", nargs="*")
    args = parser.parse_args()
    root = Path(args.out)
    root.mkdir(parents=True, exist_ok=True)
    jobs = []
    for server in ("dnsmasq", "kea", "udhcpd", "iscdhcpd"):
        for client in ("udhcpc", "dhclient", "dhcpcd"):
            jobs += [("lease", server, client)]
        # udhcpc keeps no lease between runs, so it never sends INIT-REBOOT.
        for client in ("dhclient", "dhcpcd"):
            jobs += [("nak", server, client)]
        jobs += [("inform", server, "dhcpcd")]
        jobs += [("decline", server, "dhcpcd"), ("decline", server, "udhcpc")]
    for client in ("udhcpc", "dhclient", "dhcpcd"):
        jobs += [("rebind", "kea", client)]
    if args.only:
        jobs = [j for j in jobs if "-".join((j[1], j[2], j[0])) in args.only]
    # One child process per scenario, run in parallel; each owns its namespaces.
    children = []
    for n, (scenario, server, client) in enumerate(jobs, start=1):
        pid = os.fork()
        if pid == 0:
            try:
                run(scenario, server, client, n, root)
            except Exception as e:  # report and exit; the parent collects
                print(f"{server}-{client}-{scenario}: {e!r}", flush=True)
                os._exit(1)
            os._exit(0)
        children.append(pid)
        time.sleep(0.5)
    for pid in children:
        os.waitpid(pid, 0)


if __name__ == "__main__":
    main()
