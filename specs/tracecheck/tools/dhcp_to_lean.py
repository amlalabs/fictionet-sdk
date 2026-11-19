#!/usr/bin/env python3
"""Turn dhcp_capture.py captures into DhcpTrace sessions.

Every DHCP datagram of a capture becomes a `Step`: its UDP payload, its IP
and link addressing, and the role it plays, which names the earlier steps
its rules refer to:

  client DISCOVER                discover
  client REQUEST with option 54  selecting (the latest OFFER from that server
                                 with its xid, and the DISCOVER that OFFER
                                 answered)
  REQUEST, no 54, ciaddr 0       initReboot (the yiaddr of the client's latest
                                 earlier DHCPACK in the capture)
  REQUEST, ciaddr set, unicast   renewing (the latest DHCPACK for ciaddr)
  REQUEST, ciaddr set, broadcast rebinding (the same)
  DECLINE, RELEASE               decline, release (the latest DHCPACK)
  INFORM                         inform (its ciaddr)
  OFFER, ACK, NAK                offer, ackRequest or ackInform, nak (the
                                 latest client message with the same xid)

The NAK scenario renumbers the server to 198.51.100.1 partway through; its
capture is two sessions, split before the run of client datagrams that
precedes the first reply from the new address.

Without --verdicts the output is DhcpTrace/Real/Eval.lean, which prints the
decision and `diagnoseSession` for every session. With --verdicts (lines
"verdict <Server>.<session> true|false") it writes one module per server
with a kernel-checked `SessionConforms` theorem or its negation per session.
A rejected session's line may name, after "false", the comma-separated
`Dhcp.Observed.Relaxation`s that accept it (tools/dhcp_verdicts.txt); the
session then also gets `_observed` (accepted by `SessionObserved` with
them), `_needs` (rejected with all other relaxations but any one of them)
and `_least` (every accepting list holds them all).
"""

import argparse
import hashlib
import ipaddress
import json
from pathlib import Path
import re
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pcap_read import frames, ip_packet  # noqa: E402
from ssh_to_lean import octets  # noqa: E402

BROADCAST_MAC = b"\xff" * 6


def options(wire):
    """Option code to value for the 'options' field (enough to assign roles)."""
    out = {}
    pos = 240
    while pos < len(wire):
        code = wire[pos]
        if code == 0:
            pos += 1
            continue
        if code == 255:
            break
        n = wire[pos + 1]
        out[code] = out.get(code, b"") + wire[pos + 2:pos + 2 + n]
        pos += 2 + n
    return out


def datagrams(pcap):
    out = []
    for ts, frame in frames(pcap):
        p = ip_packet(frame)
        if p is None or p[2] != 4:
            continue
        dst_mac, src_mac, _, header, body = p
        if header[9] != 17:
            continue
        sport, dport = struct.unpack(">HH", body[:4])
        if {sport, dport} - {67, 68}:
            continue
        wire = body[8:struct.unpack(">H", body[4:6])[0]]
        opts = options(wire)
        out.append({
            "time": ts, "wire": wire, "op": wire[0], "xid": wire[4:8],
            "ciaddr": int.from_bytes(wire[12:16], "big"),
            "yiaddr": int.from_bytes(wire[16:20], "big"),
            "type": opts.get(53, b"\x00")[0], "opts": opts,
            "src": int.from_bytes(header[12:16], "big"),
            "dst": int.from_bytes(header[16:20], "big"), "dport": dport,
            "bcast": dst_mac == BROADCAST_MAC, "dst_mac": dst_mac,
            "ihl": len(header),
        })
    return out


DISCOVER, OFFER, REQUEST, DECLINE, ACK, NAK, RELEASE, INFORM = 1, 2, 3, 4, 5, 6, 7, 8


def latest(ds, before, pred):
    for j in range(before - 1, -1, -1):
        if pred(ds[j]):
            return j
    return None


def roles(ds):
    out = []
    for i, d in enumerate(ds):
        t = d["type"]
        need = None
        if d["op"] == 1:
            if t == DISCOVER:
                role = ".discover"
            elif t == REQUEST and 54 in d["opts"] and d["ciaddr"] == 0:
                o = latest(ds, i, lambda e: e["type"] == OFFER and e["xid"] == d["xid"]
                           and e["opts"].get(54) == d["opts"][54])
                if o is None:
                    o = latest(ds, i, lambda e: e["type"] == OFFER
                               and e["opts"].get(54) == d["opts"][54])
                q = latest(ds, o, lambda e: e["type"] == DISCOVER and e["xid"] == ds[o]["xid"])
                need = (o, q)
                role = f".selecting {o} {q}"
            elif t == REQUEST and d["ciaddr"] == 0:
                a = latest(ds, i, lambda e: e["type"] == ACK and e["op"] == 2)
                known = ds[a]["yiaddr"] if a is not None else \
                    int.from_bytes(d["opts"].get(50, b"\0\0\0\0"), "big")
                role = f".initReboot 0x{known:08x}"
            elif t == REQUEST:
                a = latest(ds, i, lambda e: e["type"] == ACK and e["yiaddr"] == d["ciaddr"])
                need = (a,)
                role = (".rebinding" if d["dst"] == 0xFFFFFFFF else ".renewing") + f" {a}"
            elif t in (DECLINE, RELEASE):
                a = latest(ds, i, lambda e: e["type"] == ACK and e["op"] == 2)
                need = (a,)
                role = (".decline" if t == DECLINE else ".release") + f" {a}"
            elif t == INFORM:
                role = f".inform 0x{d['ciaddr']:08x}"
            else:
                raise ValueError(f"client message type {t}")
        else:
            r = latest(ds, i, lambda e: e["op"] == 1 and e["xid"] == d["xid"])
            need = (r,)
            if t == OFFER:
                role = f".offer {r}"
            elif t == ACK:
                role = (".ackInform" if ds[r]["type"] == INFORM else ".ackRequest") + f" {r}"
            elif t == NAK:
                role = f".nak {r}"
            else:
                raise ValueError(f"server message type {t}")
        if need and any(x is None for x in need):
            raise ValueError(f"datagram {i}: no earlier datagram for its role")
        out.append(role)
    return out


def split_phases(ds):
    """Split before the client run preceding the first reply from 198.51.100.1."""
    new = int(ipaddress.IPv4Address("198.51.100.1"))
    j = next((k for k, d in enumerate(ds) if d["op"] == 2 and d["src"] == new), None)
    if j is None:
        return [(int(ipaddress.IPv4Address("192.0.2.1")), ds)]
    i = j
    while i > 0 and ds[i - 1]["op"] == 1:
        i -= 1
    return [(int(ipaddress.IPv4Address("192.0.2.1")), ds[:i]), (new, ds[i:])]


def lean_steps(name, ds, rs):
    lines = [f"def {name} : List Step := ["]
    for k, (d, r) in enumerate(zip(ds, rs)):
        src = "none" if d["src"] is None else f"some 0x{d['src']:08x}"
        link = "none" if d["bcast"] else "some [" + ", ".join(f"0x{b:02x}" for b in d["dst_mac"]) + "]"
        lines.append(f"  -- {k}")
        lines.append(f"  ⟨{r}, ⟨{octets(d['wire'], '      ')},\n"
                     f"    ⟨{src}, 0x{d['dst']:08x}, {d['dport']}, {str(d['bcast']).lower()}, "
                     f"{link}, {d['ihl']}⟩⟩⟩" + ("," if k + 1 < len(ds) else "]"))
    return "\n".join(lines) + "\n"


def camel(*parts):
    words = "-".join(parts).split("-")
    return words[0] + "".join(w[:1].upper() + w[1:] for w in words[1:])


SERVER_NAMES = {"dnsmasq": "Dnsmasq", "kea": "Kea", "udhcpd": "Udhcpd", "iscdhcpd": "IscDhcpd"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    parser.add_argument("traces", type=Path, help="the DhcpTrace/Real directory")
    parser.add_argument("--verdicts", type=Path)
    args = parser.parse_args()

    servers = {}
    for meta_path in sorted(args.captures.glob("*/meta.json")):
        meta = json.loads(meta_path.read_text())
        pcap = meta_path.parent / "capture.pcap"
        ds = datagrams(pcap)
        if not ds:
            print(f"skip {meta_path.parent.name}: no DHCP datagrams", file=sys.stderr)
            continue
        mac = bytes.fromhex(meta["clientMac"].replace(":", ""))
        digest = hashlib.sha256(pcap.read_bytes()).hexdigest()
        phases = split_phases(ds) if meta["scenario"] == "nak" else split_phases(ds)[:1]
        for n, (server_ip, part) in enumerate(phases):
            name = camel(meta["client"], meta["scenario"]) + (f"Phase{n + 1}" if len(phases) > 1 else "")
            servers.setdefault(SERVER_NAMES[meta["server"]], []).append(
                (name, mac, server_ip, part, roles(part), digest, meta))

    verdicts = {}
    relaxations = {}
    if args.verdicts:
        for line in args.verdicts.read_text().splitlines():
            if m := re.fullmatch(r"verdict (\w+)\.(\w+) (true|false)(?: (\w+(?:,\w+)*))?", line.strip()):
                verdicts[(m[1], m[2])] = m[3] == "true"
                if m[4]:
                    if m[3] == "true":
                        raise ValueError(f"{m[1]}.{m[2]} conforms and names relaxations")
                    relaxations[(m[1], m[2])] = m[4].split(",")
        want = {(s, x[0]) for s, xs in servers.items() for x in xs}
        if set(verdicts) != want:
            raise ValueError(f"verdicts and sessions differ: {set(verdicts) ^ want}")

    args.traces.mkdir(parents=True, exist_ok=True)
    opts = ["set_option maxRecDepth 16384", "set_option maxHeartbeats 16000000",
            "set_option Elab.async false", ""]

    def session(name, mac, server_ip, part, rs):
        link = f"def {name}Link : Link := ⟨[{', '.join(f'0x{b:02x}' for b in mac)}], 0x{server_ip:08x}⟩"
        return link + "\n\n" + lean_steps(name, part, rs)

    if not args.verdicts:
        # One file per server, so the eval runs build in parallel.
        (args.traces / "Eval").mkdir(exist_ok=True)
        for server, xs in servers.items():
            out = ["import DhcpTrace.Diagnose", "", f"namespace DhcpTrace.Real.Eval.{server}",
                   "open DhcpTrace Dhcp", ""] + opts
            for name, mac, server_ip, part, rs, _, _ in xs:
                out.append(session(name, mac, server_ip, part, rs))
                out.append(f'#eval s!"verdict {server}.{name} {{checkSession {name}Link {name}}}"')
                out.append(f'#eval s!"diagnose {server}.{name} {{diagnoseSession {name}Link {name}}}"\n')
            out.append(f"end DhcpTrace.Real.Eval.{server}")
            (args.traces / "Eval" / f"{server}.lean").write_text("\n".join(out) + "\n")
        return

    for server, xs in servers.items():
        out = ["module", "", "public import DhcpTrace.Observed", "import all DhcpTrace.Observed", "",
               f"/-! Sessions with {server}, captured on a veth pair by tools/dhcp_capture.py and",
               "generated by tools/dhcp_to_lean.py. Raw capture SHA-256 per session:", ""]
        for name, *_rest in xs:
            digest, meta = _rest[-2], _rest[-1]
            out.append(f"* `{name}`: {meta['server']} with {meta['client']}, {meta['scenario']}, `{digest}`")
        out += ["-/", "", "public section", "", f"namespace DhcpTrace.Real.{server}",
                "open DhcpTrace Dhcp Dhcp.Observed", ""] + opts
        for name, mac, server_ip, part, rs, _, _ in xs:
            out.append(session(name, mac, server_ip, part, rs))
            if verdicts[(server, name)]:
                out.append(f"theorem {name}_conforms : SessionConforms {name}Link {name} := by\n"
                           "  decide +kernel\n")
            else:
                out.append(f"theorem {name}_rejected : ¬ SessionConforms {name}Link {name} := by\n"
                           "  decide +kernel\n")
                if (server, name) in relaxations:
                    need = "([" + ", ".join("." + r for r in relaxations[(server, name)]) + "] : List Relaxation)"
                    out.append(f"theorem {name}_observed : SessionObserved {need} {name}Link {name} := by\n"
                               "  decide +kernel\n")
                    out.append(f"theorem {name}_needs : ∀ r ∈ {need},\n"
                               f"    ¬ SessionObserved (Relaxation.all.erase r) {name}Link {name} := by\n"
                               "  decide +kernel\n")
                    out.append(f"theorem {name}_least : ∀ allowed, SessionObserved allowed {name}Link {name} →\n"
                               f"    ∀ r ∈ {need}, r ∈ allowed :=\n"
                               f"  least_of_needs {name}_needs\n")
        out.append(f"end DhcpTrace.Real.{server}")
        (args.traces / f"{server}.lean").write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
