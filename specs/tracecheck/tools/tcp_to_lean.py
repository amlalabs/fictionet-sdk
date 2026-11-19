#!/usr/bin/env python3
"""Project all captured IP packets to TCP and generate Lean verdicts.

Loopback captures: tcp_to_lean.py CAPTURE OUTPUT [--verdicts LOG].
Internet captures: tcp_to_lean.py --internet PACKAGE CAPTURE... [--verdicts LOG]
writes TcpTrace/Traces/Internet/Packets<Group>.lean (the IP packets) and
<Group>.lean (TCP captures with #eval verdicts, or with verdict theorems when
--verdicts names the build log of the #eval run)."""

import argparse
import ipaddress
import json
from pathlib import Path
import re
import struct


def project(packet, ports):
    ip = bytes.fromhex(packet["ip"])
    version = ip[0] >> 4
    if version == 4:
        offset = (ip[0] & 15) * 4
        length = int.from_bytes(ip[2:4], "big")
        source, dest = ip[12:16], ip[16:20]
        if ip[9] != 6 or offset < 20 or int.from_bytes(ip[6:8], "big") & 0x3FFF:
            raise ValueError("expected unfragmented IPv4 TCP")
    elif version == 6:
        offset = 40
        length = 40 + int.from_bytes(ip[4:6], "big")
        source, dest = ip[8:24], ip[24:40]
        if ip[6] != 6:
            raise ValueError("expected IPv6 TCP without extension headers")
    else:
        raise ValueError(f"unknown IP version {version}")
    if len(ip) != length:
        raise ValueError("incomplete or oversized IP packet")
    tcp = ip[offset:]
    if set(struct.unpack_from("!HH", tcp)) != set(ports):
        raise ValueError("packet outside captured connection")
    return (version, int(ipaddress.ip_address(source)), int(ipaddress.ip_address(dest)),
            tcp, packet["checksum_partial"])


def connection(name, capture):
    if not re.fullmatch(r"[a-z][a-zA-Z0-9]*", name):
        raise ValueError(f"invalid Lean identifier {name!r}")
    ports = capture["client_port"], capture["server_port"]
    packets = [project(p, ports) for p in capture["packets"]]
    version, src, dst, _, _ = packets[0]
    if any(v != version or {s, d} != {src, dst} for v, s, d, _, _ in packets):
        raise ValueError("addresses change within a connection")
    lines = [f"def {name} : Capture :=", f"  {{ net := .ipv{version} {src} {dst}",
             f"    clientPort := {ports[0]}", f"    serverPort := {ports[1]}",
             "    tap := .both",
             "    packets := ["]
    for _, _, _, tcp, partial in packets:
        lines.append("      { bytes := [")
        for i in range(0, len(tcp), 12):
            values = ", ".join(f"0x{b:02x}" for b in tcp[i:i + 12])
            lines.append("        " + values + ("," if i + 12 < len(tcp) else ""))
        lines.append(f"      ], checksumPartial := {str(partial).lower()} }},")
    lines[-1] = lines[-1].removesuffix(",")
    return lines + ["    ] }", ""]


def read_verdicts(path, pattern=r"verdict ([a-zA-Z0-9]+) (\S+)"):
    """The `verdict <name> <value>` lines Lean printed, wherever they appear in a
    log line."""
    verdicts = {}
    for line in path.read_text(encoding="utf-8").splitlines() if path else []:
        match = re.search(pattern, line)
        if match:
            name, value = match.groups()
            if name in verdicts and verdicts[name] != value:
                raise ValueError(f"conflicting verdicts for {name}")
            verdicts[name] = value
    return verdicts


# Internet captures (tcp_capture.py --targets): every IP packet of a connection,
# kept once in TcpTrace/Traces/Internet/Packets<Group>.lean and projected to TCP
# segments here and to IP packets by ip_to_lean.py.

COOKIE = re.compile(rb"^(set-)?cookie2?:", re.IGNORECASE | re.MULTILINE)


def group_of(name):
    """Connections are grouped by the lowercase prefix of their name:
    headExampleCom is in group Head, lossBulkX in LossBulk."""
    match = re.fullmatch(r"(loss[A-Z][a-z]+|[a-z]+)[A-Z][a-zA-Z0-9]*", name)
    if not match:
        raise ValueError(f"invalid connection name {name!r}")
    prefix = match.group(1)
    return prefix[0].upper() + prefix[1:]


def cleartext(capture):
    """The TCP payload octets of a connection, both directions, in capture order."""
    data = b""
    for packet in capture["packets"]:
        ip = bytes.fromhex(packet["ip"])
        tcp = ip[(ip[0] & 15) * 4:]
        data += tcp[(tcp[12] >> 4) * 4:]
    return data


def internet_connections(paths, exclude):
    """The connections of the captures, in order, without the excluded ones and
    without any whose cleartext carries a cookie header (no cookies go into the
    repository; TLS payloads are ciphertext)."""
    kept = {}
    for path in paths:
        for name, capture in json.loads(path.read_text(encoding="utf-8"))["connections"].items():
            if name in kept:
                raise ValueError(f"duplicate connection {name}")
            if name in exclude:
                print(f"skipped {name}: excluded")
                continue
            if capture["scenario"] not in ("tls", "tlsGet") and COOKIE.search(cleartext(capture)):
                print(f"skipped {name}: cleartext carries a cookie header")
                continue
            for packet in capture["packets"]:
                if packet["checksum_partial"]:
                    raise ValueError(f"{name}: checksum offload was on during the capture")
            kept[name] = capture
    return kept


def lean_bytes(data):
    return "[" + ", ".join(f"0x{b:02x}" for b in data) + "]"


def packets_module(group, connections):
    output = [f"/-! Every IP packet of the {group} connections, captured on the host's",
              "interface by tools/tcp_capture.py --targets and generated by",
              "tools/tcp_to_lean.py --internet. `true` marks a packet the host sent. -/", "",
              "namespace TcpTrace.Traces.Internet", ""]
    for name, capture in connections.items():
        refs = []
        for i, packet in enumerate(capture["packets"]):
            output.append(f"def {name}P{i} : List UInt8 := {lean_bytes(bytes.fromhex(packet['ip']))}")
            refs.append(f"({str(packet['outgoing']).lower()}, {name}P{i})")
        output.append(f"/-- {capture['host']} ({capture['address']}), {capture['scenario']}: "
                      f"{capture['note']} -/")
        output.append(f"def {name}Packets : List (Bool × List UInt8) := [")
        output.extend("  " + ref + ("," if i + 1 < len(refs) else "") for i, ref in enumerate(refs))
        output.extend(["]", ""])
    output.extend(["end TcpTrace.Traces.Internet", ""])
    return output


def tcp_internet_capture(name, capture):
    ports = capture["client_port"], capture["server_port"]
    packets = [project(p, ports) for p in capture["packets"]]
    version, src, dst, _, _ = packets[0]
    if version != 4 or any(v != version or {s, d} != {src, dst} for v, s, d, _, _ in packets):
        raise ValueError(f"{name}: expected one IPv4 address pair")
    if not capture["packets"][0]["outgoing"]:
        raise ValueError(f"{name}: the first packet is not the host's")
    return [f"def {name} : Capture :=", f"  {{ net := .ipv4 {src} {dst}",
            f"    clientPort := {ports[0]}", f"    serverPort := {ports[1]}",
            "    tap := .client",
            f"    packets := ofIpv4 {name}Packets }}", ""]


def internet(args):
    connections = internet_connections(args.inputs, set(args.exclude))
    groups = {}
    for name, capture in connections.items():
        groups.setdefault(group_of(name), {})[name] = capture
    verdicts = read_verdicts(args.verdicts, r"verdict ([a-zA-Z0-9]+) (true|false)$") if args.verdicts else {}
    directory = args.internet / "TcpTrace" / "Traces" / "Internet"
    directory.mkdir(parents=True, exist_ok=True)
    for group, members in groups.items():
        (directory / f"Packets{group}.lean").write_text(
            "\n".join(packets_module(group, members)), encoding="utf-8")
        if args.tcp_groups is not None and group not in args.tcp_groups:
            continue
        output = ["import TcpTrace.Diagnose", f"import TcpTrace.Traces.Internet.Packets{group}", "",
                  f"/-! TCP verdicts for the {group} connections (tools/tcp_to_lean.py --internet). -/",
                  "", "namespace TcpTrace.Traces.Internet", "",
                  "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
        for name, capture in members.items():
            output.extend(tcp_internet_capture(name, capture))
            if args.verdicts:
                if name not in verdicts:
                    raise ValueError(f"no verdict for {name}")
                negation = "¬ " if verdicts[name] == "false" else ""
                output.append(f"theorem {name}_verdict : {negation}Conforms {name} := by decide +kernel")
            else:
                output.extend([
                    f'#eval IO.println ("verdict {name} " ++ toString (decide (Conforms {name})))',
                    f'#eval IO.println ("failures {name} " ++ toString (repr (failures {name})))'])
            output.append("")
        output.extend(["end TcpTrace.Traces.Internet", ""])
        (directory / f"{group}.lean").write_text("\n".join(output), encoding="utf-8")
        print(f"{group}: {len(members)} connections")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, nargs="+",
                        help="capture and output (loopback), or captures (--internet)")
    parser.add_argument("--verdicts", type=Path)
    parser.add_argument("--internet", type=Path, metavar="PACKAGE",
                        help="write Internet capture modules under this tracecheck package")
    parser.add_argument("--tcp-groups", type=lambda s: s.split(","),
                        help="groups to write TCP verdict modules for (default: all)")
    parser.add_argument("--exclude", type=lambda s: s.split(","), default=[],
                        help="connections to leave out")
    args = parser.parse_args()
    if args.internet:
        internet(args)
        return
    if len(args.inputs) != 2:
        parser.error("loopback mode takes a capture and an output")
    args.capture, args.output = args.inputs
    captures = json.loads(args.capture.read_text(encoding="utf-8"))["connections"]
    verdicts = read_verdicts(args.verdicts, r"^verdict ([a-zA-Z0-9]+) (true|false)$")
    if args.verdicts and verdicts.keys() != captures.keys():
        raise ValueError("verdict and capture names differ")

    output = ["import TcpTrace.Diagnose", "",
              "/-! Linux loopback packet captures generated by tools/tcp_to_lean.py. -/", "",
              "namespace TcpTrace.Traces.Linux", "",
              "set_option maxRecDepth 16000", "set_option maxHeartbeats 4000000", ""]
    for name, capture in captures.items():
        output.extend(connection(name, capture))
        if args.verdicts:
            negation = "¬ " if verdicts[name] == "false" else ""
            output.append(f"theorem {name}_verdict : {negation}Conforms {name} := by decide +kernel")
        else:
            output.extend([f'#eval IO.println ("verdict {name} " ++ toString (decide (Conforms {name})))',
                           f"#eval failures {name}"])
        output.append("")
    output.extend(["end TcpTrace.Traces.Linux", ""])
    args.output.write_text("\n".join(output), encoding="utf-8")


if __name__ == "__main__":
    main()
