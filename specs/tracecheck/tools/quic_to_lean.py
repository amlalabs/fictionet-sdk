#!/usr/bin/env python3
"""Build frame witnesses for QUIC packet payloads: the local tap captures
(quic_capture.py) or the network captures opened by quic_decrypt.py."""

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
from itertools import groupby
import json
from pathlib import Path
import re


def hex_expr(data):
    def literal(part):
        rows = [", ".join(f"0x{b:02x}" for b in part[i:i + 16])
                for i in range(0, len(part), 16)]
        return "[" + ",\n        ".join(rows) + "]"

    parts = []
    start = 0
    for match in re.finditer(rb"\x00{16,}", data):
        if start < match.start():
            parts.append(literal(data[start:match.start()]))
        parts.append(f"List.replicate {match.end() - match.start()} 0")
        start = match.end()
    if start < len(data):
        parts.append(literal(data[start:]))
    return "(" + " ++ ".join(parts) + ")" if parts else "[]"


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, length):
        end = self.pos + length
        if end > len(self.data):
            raise ValueError(f"truncated frame at payload offset {self.pos}")
        part = self.data[self.pos:end]
        self.pos = end
        return part

    def varint(self):
        width = 1 << (self.data[self.pos] >> 6) if self.pos < len(self.data) else 1
        raw = self.take(width)
        return int.from_bytes(raw, "big") & ((1 << (8 * width - 2)) - 1), raw


@dataclass
class Frame:
    kind: int
    wire_kind: bytes
    fields: list
    tail: bytes
    meaning: str

    @property
    def padding(self):
        return self.kind == 0 and self.wire_kind == b"\x00"

    def lean(self):
        return (f"⟨{self.meaning}, {self.kind}, {hex_expr(self.wire_kind)}, "
                f"[{', '.join(map(hex_expr, self.fields))}], {hex_expr(self.tail)}⟩")


def frame(reader):
    kind, wire_kind = reader.varint()
    fields = []
    tail = b""

    def varint():
        value, raw = reader.varint()
        fields.append(raw)
        return value

    if kind == 0:
        meaning = ".padding"
    elif kind == 1:
        meaning = ".ping"
    elif kind in (2, 3):
        largest, delay, count, first = varint(), varint(), varint(), varint()
        ranges = [f"⟨{varint()}, {varint()}⟩" for _ in range(count)]
        ecn = f"(some ⟨{varint()}, {varint()}, {varint()}⟩)" if kind == 3 else "none"
        meaning = f".ack {largest} {delay} {first} [{', '.join(ranges)}] {ecn}"
    elif kind == 4:
        meaning = f".resetStream {varint()} {varint()} {varint()}"
    elif kind == 5:
        meaning = f".stopSending {varint()} {varint()}"
    elif kind == 6:
        offset, length = varint(), varint()
        tail = reader.take(length)
        meaning = f".crypto {offset} {hex_expr(tail)}"
    elif kind == 7:
        tail = reader.take(varint())
        meaning = f".newToken {hex_expr(tail)}"
    elif 8 <= kind <= 15:
        stream = varint()
        offset = varint() if kind & 4 else 0
        length = varint() if kind & 2 else len(reader.data) - reader.pos
        tail = reader.take(length)
        meaning = f".stream {stream} {offset} {hex_expr(tail)} {'true' if kind & 1 else 'false'}"
    elif kind == 0x10:
        meaning = f".maxData {varint()}"
    elif kind == 0x11:
        meaning = f".maxStreamData {varint()} {varint()}"
    elif kind in (0x12, 0x13):
        meaning = f".maxStreams {'.bidi' if kind == 0x12 else '.uni'} {varint()}"
    elif kind == 0x14:
        meaning = f".dataBlocked {varint()}"
    elif kind == 0x15:
        meaning = f".streamDataBlocked {varint()} {varint()}"
    elif kind in (0x16, 0x17):
        meaning = f".streamsBlocked {'.bidi' if kind == 0x16 else '.uni'} {varint()}"
    elif kind == 0x19:
        meaning = f".retireConnectionId {varint()}"
    elif kind in (0x1A, 0x1B):
        tail = reader.take(8)
        name = "pathChallenge" if kind == 0x1A else "pathResponse"
        meaning = f".{name} {hex_expr(tail)}"
    elif kind == 0x18:
        seq, retire = varint(), varint()
        size = reader.take(1)
        cid = reader.take(size[0])
        token = reader.take(16)
        tail = size + cid + token
        meaning = f".newConnectionId {seq} {retire} {hex_expr(cid)} {hex_expr(token)}"
    elif kind == 0x1C:
        code, trigger, length = varint(), varint(), varint()
        tail = reader.take(length)
        meaning = f".connectionCloseQuic {code} {trigger} {hex_expr(tail)}"
    elif kind == 0x1D:
        code, length = varint(), varint()
        tail = reader.take(length)
        meaning = f".connectionCloseApp {code} {hex_expr(tail)}"
    elif kind == 0x1E:
        meaning = ".handshakeDone"
    else:
        raise ValueError(f"frame type 0x{kind:x} is not an RFC 9000 frame")
    return Frame(kind, wire_kind, fields, tail, meaning)


def packet(row):
    payload = bytes.fromhex(row["payload"])
    reader = Reader(payload)
    frames = []
    while reader.pos < len(payload):
        frames.append(frame(reader))
    lean_frames = []
    for padding, group in groupby(frames, key=lambda f: f.padding):
        if padding:
            lean_frames.append(f"List.replicate {sum(1 for _ in group)} padding")
        else:
            lean_frames.append("[\n      " + ",\n      ".join(f.lean() for f in group) + "\n    ]")
    return (f"  {{ fromServer := {str(row['from_server']).lower()}"
            f", header := {hex_expr(bytes.fromhex(row['header']))}, number := {row['number']},\n"
            f"    payload := {hex_expr(payload)},\n"
            f"    frames := {' ++ '.join(lean_frames) if lean_frames else '[]'} }}")


def read_verdicts(path, names):
    """`verdict NAME true|false` and `failures NAME <Lean term>` lines, one each per name."""
    verdicts, failures = {}, {}
    for line in path.read_text(encoding="utf-8").splitlines():
        line = re.sub(r"^info: .*?:\d+:\d+: ", "", line.strip())
        if match := re.fullmatch(r"verdict ([A-Za-z0-9]+) (true|false)", line):
            table, (name, value) = verdicts, match.groups()
        elif match := re.fullmatch(r"(vn|retry) ([A-Za-z0-9]+) (true|false)", line):
            kind, name, value = match.groups()
            table, name = verdicts, f"{kind}:{name}"
        elif match := re.fullmatch(r"failures ([A-Za-z0-9]+) (\[.*\])", line):
            table, (name, value) = failures, match.groups()
        else:
            continue
        if table.get(name, value) != value:
            raise ValueError(f"conflicting lines for {name}")
        table[name] = value
    # The build log also holds other packages' lines (the HTTP/3 ones are prefixed Http3).
    verdicts = {k: v for k, v in verdicts.items() if k.split(":")[-1] in names}
    if {k for k in verdicts if ":" not in k} != set(names):
        raise ValueError(f"verdicts for {sorted(verdicts)} but captures {sorted(names)}")
    return verdicts, failures


def long_fields(wire):
    """RFC 9000 17.2: (first byte, version, DCID, SCID, offset after the SCID)."""
    dlen = wire[5]
    dcid = wire[6:6 + dlen]
    slen = wire[6 + dlen]
    scid = wire[7 + dlen:7 + dlen + slen]
    return wire[0], int.from_bytes(wire[1:5], "big"), dcid, scid, 7 + dlen + slen


def unprotected_views(capture):
    """Lean definitions of the capture's Version Negotiation and Retry, if any."""
    out = []
    vns = [u for u in capture["unprotected"] if u["kind"] == "version_negotiation"]
    retries = [u for u in capture["unprotected"] if u["kind"] == "retry"]
    if len(vns) > 1 or len(retries) > 1:
        raise ValueError("more than one Version Negotiation or Retry packet")
    if vns:
        vn = vns[0]
        wire = bytes.fromhex(vn["wire"])
        probes = [u for u in capture["unprotected"]
                  if u["kind"] == "other_version" and not u["from_server"] and u["time_ns"] <= vn["time_ns"]]
        probe = bytes.fromhex(probes[-1]["wire"])
        if probe.hex() not in capture["client_datagrams"]:
            raise ValueError("the probe is not a whole client datagram")
        _, _, pdcid, pscid, pend = long_fields(probe)
        b0, _, dcid, scid, end = long_fields(wire)
        if (len(wire) - end) % 4:
            raise ValueError("Version Negotiation list is not whole 32-bit versions")
        versions = [int.from_bytes(wire[i:i + 4], "big") for i in range(end, len(wire), 4)]
        out += ["/-- The client's packet of a reserved version (its header through the",
                "Source Connection ID; the datagram size is from the capture) and the",
                "server's Version Negotiation packet. -/",
                "def vn : VnView where",
                f"  probe := {hex_expr(probe[:pend])}",
                f"  probeDatagram := {len(probe)}",
                f"  probeDcid := {hex_expr(pdcid)}",
                f"  probeScid := {hex_expr(pscid)}",
                f"  wire := {hex_expr(wire)}",
                f"  unused := {b0 & 0x7F}",
                f"  dcid := {hex_expr(dcid)}",
                f"  scid := {hex_expr(scid)}",
                f"  versions := [{', '.join(f'0x{v:08x}' for v in versions)}]", ""]
    if retries:
        retry = retries[0]
        wire = bytes.fromhex(retry["wire"])
        clients = [p for p in capture["packets"] if not p["from_server"] and p["level"] == "initial"]
        first = bytes.fromhex(next(p for p in clients if p["time_ns"] < retry["time_ns"])["header"])
        after = bytes.fromhex(next(p for p in clients if p["time_ns"] > retry["time_ns"])["header"])
        _, _, fdcid, fscid, _ = long_fields(first)
        b0, _, dcid, scid, end = long_fields(wire)
        _, _, _, _, nend = long_fields(after)
        width = 1 << (after[nend] >> 6)
        out += [f"/-- The Retry and the client Initials around it. tools/quic_decrypt.py found its",
                f"Retry Integrity Tag (RFC 9001 5.8) {'valid' if retry['tag_valid'] else 'INVALID'}. -/",
                "def retry : RetryView where",
                f"  first := {hex_expr(first)}",
                f"  firstDcid := {hex_expr(fdcid)}",
                f"  firstScid := {hex_expr(fscid)}",
                f"  wire := {hex_expr(wire)}",
                f"  unused := {b0 & 0x0F}",
                f"  dcid := {hex_expr(dcid)}",
                f"  scid := {hex_expr(scid)}",
                f"  token := {hex_expr(wire[end:-16])}",
                f"  tag := {hex_expr(wire[-16:])}",
                f"  next := {hex_expr(after)}",
                f"  nextTokenLen := {hex_expr(after[nend:nend + width])}", ""]
    return out


def local(args):
    traces = {name: json.loads((args.directory / name / "packets.json").read_text())["packets"]
              for name in ("aioquic", "curl")}
    verdicts = read_verdicts(args.verdicts, traces)[0] if args.verdicts else {}

    output = ["import QuicTrace.Diagnose", "",
              "/-! Local QUIC traces generated by tools/quic_to_lean.py. -/", "",
              "namespace QuicTrace.Traces.Local", "",
              "set_option maxRecDepth 16000", "set_option maxHeartbeats 4000000", ""]
    for name, rows in traces.items():
        output.extend([f"def {name} : List PacketView := [",
                       ",\n".join(packet(row) for row in rows), "]", ""])
        if verdicts:
            negation = "¬ " if verdicts[name] == "false" else ""
            output.append(f"theorem {name}_verdict : {negation}Conforms {name} := by decide +kernel")
        else:
            output.extend([f'#eval IO.println ("verdict {name} " ++ toString (decide (Conforms {name})))',
                           f"#eval failures {name}"])
        output.append("")
    output.extend(["end QuicTrace.Traces.Local", ""])
    args.output.write_text("\n".join(output), encoding="utf-8")


def module_name(target, scenario):
    return "".join(part[:1].upper() + part[1:] for part in f"{target}-{scenario}".split("-"))


def net_connections(run):
    """(module name, connection directory) for every connection of a quic_capture_net.py run."""
    found = []
    for directory in sorted(run.glob("*/*/packets.json")):
        directory = directory.parent
        found.append((module_name(directory.parent.name, directory.name), directory))
    return found


def provenance(directory, capture):
    record = json.loads((directory / "connection.json").read_text(encoding="utf-8"))
    pcap = hashlib.sha256((directory / "capture.pcap").read_bytes()).hexdigest()
    kinds = Counter(u["kind"] for u in capture["unprotected"])
    lines = [f"{record['peer']} at {record['host']}:{record['port']}, scenario `{record['scenario']}`,",
             f"captured from AWS us-east-1 by tools/quic_capture_net.py (aioquic client) and",
             f"opened by tools/quic_decrypt.py. Capture SHA-256 `{pcap}`.",
             f"`trace` holds the {len(capture['packets'])} packets the client's keys open, in wire order."]
    if kinds:
        lines.append("Not frames, so not in `trace`: " +
                     ", ".join(f"{n} {k.replace('_', ' ')}" for k, n in sorted(kinds.items())) + ".")
    for u in capture["undecryptable"]:
        lines.append(f"Not opened, so not in `trace`: a {'server' if u['from_server'] else 'client'} "
                     f"{u['level']} packet ({u['reason']}).")
    if capture.get("other_connections"):
        lines.append(f"Left out: {capture['other_connections']} datagrams between the server and "
                     "another local port (an earlier connection to the same server).")
    if not record.get("completed", False):
        lines.append(f"The client stopped with: {record.get('error', 'unknown')}.")
    return lines


def net(args):
    connections = net_connections(args.run)
    names = [name for name, _ in connections]
    verdicts, failures = read_verdicts(args.verdicts, names) if args.verdicts else ({}, {})
    args.output.mkdir(parents=True, exist_ok=True)
    for name, directory in connections:
        capture = json.loads((directory / "packets.json").read_text(encoding="utf-8"))
        output = ["import QuicTrace.Diagnose", "", "/-!",
                  *provenance(directory, capture), "-/", "",
                  f"namespace QuicTrace.Traces.Net.{name}", "",
                  "set_option maxRecDepth 16000", "set_option maxHeartbeats 4000000", "",
                  # One definition per packet keeps each term within the elaborator's depth.
                  *[f"def packet{i} : PacketView :=\n{packet(row)}\n"
                    for i, row in enumerate(capture["packets"])],
                  "def trace : List PacketView := [" +
                  ", ".join(f"packet{i}" for i in range(len(capture["packets"]))) + "]", ""]
        extra = unprotected_views(capture)
        output[0:1] = ["import QuicTrace.Unprotected"] if extra else output[0:1]
        output.extend(extra)
        checks = [("verdict", "Conforms trace")]
        if any(line.startswith("def vn ") for line in extra):
            checks.append(("vn", "VnOk vn"))
        if any(line.startswith("def retry ") for line in extra):
            checks.append(("retry", "RetryOk retry ∧ RetryInTrace trace retry"))
        for kind, prop in checks:
            if verdicts:
                key = name if kind == "verdict" else f"{kind}:{name}"
                negation = "¬ " if verdicts[key] == "false" else ""
                output.append(f"theorem {kind}_ok : {negation}{prop} := by decide +kernel")
                if kind == "verdict" and negation:
                    output.append(f"theorem rejected : failures trace = {failures[name]} := by decide +kernel")
            else:
                output.append(f'#eval IO.println ("{kind} {name} " ++ toString (decide ({prop})))')
        if not verdicts:
            output.append(f'#eval IO.println ("failures {name} " ++ reprStr (failures trace))')
        output.extend(["", f"end QuicTrace.Traces.Net.{name}", ""])
        (args.output / f"{name}.lean").write_text("\n".join(output), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode")
    one = sub.add_parser("local", help="the aioquic and curl captures of quic_capture.py")
    one.add_argument("directory", type=Path)
    one.add_argument("output", type=Path)
    one.add_argument("--verdicts", type=Path)
    many = sub.add_parser("net", help="one module per connection of a quic_capture_net.py run")
    many.add_argument("run", type=Path)
    many.add_argument("output", type=Path, help="the QuicTrace/Traces/Net directory")
    many.add_argument("--verdicts", type=Path, help="build log with the verdict and failures lines")
    args = parser.parse_args()
    if args.mode == "net":
        net(args)
    elif args.mode == "local":
        local(args)
    else:
        parser.error("choose local or net")


if __name__ == "__main__":
    main()
