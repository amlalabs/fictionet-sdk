#!/usr/bin/env python3
"""Build frame witnesses for all QUIC packet payloads recorded at the tap."""

import argparse
from dataclasses import dataclass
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
    elif kind == 6:
        offset, length = varint(), varint()
        tail = reader.take(length)
        meaning = f".crypto {offset} {hex_expr(tail)}"
    elif 8 <= kind <= 15:
        stream = varint()
        offset = varint() if kind & 4 else 0
        length = varint() if kind & 2 else len(reader.data) - reader.pos
        tail = reader.take(length)
        meaning = f".stream {stream} {offset} {hex_expr(tail)} {'true' if kind & 1 else 'false'}"
    elif kind == 0x11:
        meaning = f".maxStreamData {varint()} {varint()}"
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
        raise ValueError(f"frame type 0x{kind:x} is outside the captured profile")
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--verdicts", type=Path)
    args = parser.parse_args()

    traces = {name: json.loads((args.directory / name / "packets.json").read_text())["packets"]
              for name in ("aioquic", "curl")}
    verdicts = {}
    if args.verdicts:
        for line in args.verdicts.read_text(encoding="utf-8").splitlines():
            if match := re.fullmatch(r"verdict ([a-z]+) (true|false)", line):
                name, value = match.groups()
                if name in verdicts:
                    raise ValueError(f"duplicate verdict for {name}")
                verdicts[name] = value
        if verdicts.keys() != traces.keys():
            raise ValueError("verdict and capture names differ")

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


if __name__ == "__main__":
    main()
