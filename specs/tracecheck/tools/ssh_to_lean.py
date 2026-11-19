#!/usr/bin/env python3
"""Turn ssh_capture.py captures into SshTrace captures.

For each <peer>-<config>.pcap the TCP connection is reassembled, checked
byte for byte against the relay's own record of what it forwarded, and cut
after each direction's first SSH_MSG_NEWKEYS. The identification lines and
the plaintext binary packets up to there become an `SshTrace.Capture`;
packets are in the order their last byte arrived at the capture point, and
each direction's sequence numbers count from zero (RFC 4253 §6.4).

Without --verdicts the output is SshTrace/Real/Eval.lean, which prints
`diagnose` and the decision for every capture. With --verdicts (lines
"verdict <Peer>.<capture> true|false", from that run) it writes one module
per peer with a kernel-checked theorem per capture: `TraceConforms` or its
negation. A rejected capture's line may name, after "false", the
comma-separated `Ssh.Observed.Relaxation`s that accept it
(tools/ssh_verdicts.txt); the capture then also gets `_observed` (accepted by
`TraceObserved` with them) and `_least` (every accepting list holds them).
"""

import argparse
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pcap_read import tcp_streams  # noqa: E402

CONFIG_NAMES = {
    "default": "clientDefault", "curve25519": "curve25519", "sntrup": "sntrup761",
    "mlkem": "mlkem768", "ecdh256": "ecdhP256", "dh14sha1": "dh14Sha1",
    "dh14sha256": "dh14Sha256",
}


def octets(data, indent="      "):
    """A Lean byte list; runs of eight or more zeros use List.replicate."""
    parts = []
    i = 0
    for run in re.finditer(rb"\x00{8,}", data):
        if run.start() > i:
            parts.append(("bytes", data[i:run.start()]))
        parts.append(("zeros", run.end() - run.start()))
        i = run.end()
    if i < len(data):
        parts.append(("bytes", data[i:]))
    out = []
    for kind, v in parts:
        if kind == "zeros":
            out.append(f"List.replicate {v} 0")
        else:
            rows = [", ".join(f"0x{b:02x}" for b in v[r:r + 14]) for r in range(0, len(v), 14)]
            out.append("[" + (",\n" + indent).join(rows) + "]")
    return (" ++\n" + indent[:-2]).join(out) if out else "[]"


def split_direction(stream, times, server):
    """Identification bytes and plaintext packets through the first NEWKEYS."""
    pos = 0
    while True:
        nl = stream.index(b"\n", pos)
        line = stream[pos:nl + 1]
        start = pos
        pos = nl + 1
        if line.startswith(b"SSH-"):
            break
        if not server:
            raise ValueError("client sent a line before its identification")
    ident = stream[0 if server else start:pos]
    packets = []
    while True:
        length = int.from_bytes(stream[pos:pos + 4], "big")
        end = pos + 4 + length
        if end > len(stream):
            raise ValueError("stream ends inside a packet before NEWKEYS")
        wire = stream[pos:end]
        packets.append((times[end - 1], wire))
        pos = end
        if wire[5] == 21:
            return ident, packets


def capture(pcap):
    relay = json.loads(pcap.with_suffix("").with_suffix(".relay.json").read_text())
    (cs, ct), (ss, st) = tcp_streams(pcap)
    rc, rs = bytes.fromhex(relay["client"]), bytes.fromhex(relay["server"])
    if cs != rc:
        raise ValueError(f"{pcap}: client stream differs from the relay's record")
    n = min(len(ss), len(rs))
    if ss[:n] != rs[:n]:
        raise ValueError(f"{pcap}: server stream differs from the relay's record")
    cid, cp = split_direction(cs, ct, False)
    sid, sp = split_direction(ss, st, True)
    rows = [(t, 0, i, "client", w) for i, (t, w) in enumerate(cp)]
    rows += [(t, 1, i, "server", w) for i, (t, w) in enumerate(sp)]
    rows.sort(key=lambda r: (r[0], r[1], r[2]))
    return cid, sid, [(side, seq, w) for _, _, seq, side, w in rows]


def lean_capture(name, cid, sid, packets):
    lines = [f"def {name} : Capture where",
             f"  clientIdent := {octets(cid, '      ')}",
             f"  serverIdent := {octets(sid, '      ')}",
             "  packets := ["]
    for i, (side, seq, wire) in enumerate(packets):
        lines.append(f"    ⟨.{side}, {seq},\n      {octets(wire, '        ')}⟩"
                     + ("," if i + 1 < len(packets) else "]"))
    return "\n".join(lines) + "\n"


def peer_name(peer):
    return peer[0].upper() + peer[1:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("captures", type=Path)
    parser.add_argument("traces", type=Path, help="the SshTrace/Real directory")
    parser.add_argument("--verdicts", type=Path)
    args = parser.parse_args()

    peers = {}
    for pcap in sorted(args.captures.glob("*.pcap")):
        peer, config = pcap.stem.split("-", 1)
        relay = pcap.with_suffix("").with_suffix(".relay.json")
        if not relay.exists():
            print(f"skip {pcap.name}: no SSH exchange (the relay recorded nothing)", file=sys.stderr)
            continue
        rec = json.loads(relay.read_text())
        if rec["client_newkeys"] is None or rec["server_newkeys"] is None:
            print(f"skip {pcap.name}: the exchange did not reach NEWKEYS", file=sys.stderr)
            continue
        peers.setdefault(peer_name(peer), []).append((CONFIG_NAMES[config], capture(pcap)))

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
        want = {(p, n) for p, cs in peers.items() for n, _ in cs}
        if set(verdicts) != want:
            raise ValueError(f"verdicts and captures differ: {set(verdicts) ^ want}")

    args.traces.mkdir(parents=True, exist_ok=True)
    header = ["set_option maxRecDepth 16384", "set_option maxHeartbeats 16000000", ""]
    if not args.verdicts:
        # One file per peer, so the eval runs build in parallel.
        (args.traces / "Eval").mkdir(exist_ok=True)
        for peer, cs in peers.items():
            out = ["import SshTrace.Diagnose", "", f"namespace SshTrace.Real.Eval.{peer}",
                   "open SshTrace", ""] + header
            for name, (cid, sid, packets) in cs:
                out.append(lean_capture(name, cid, sid, packets))
                out.append(f'#eval s!"verdict {peer}.{name} {{decide (TraceConforms {name})}}"')
                out.append(f'#eval s!"diagnose {peer}.{name} {{diagnose {name}}}"\n')
            out.append(f"end SshTrace.Real.Eval.{peer}")
            (args.traces / "Eval" / f"{peer}.lean").write_text("\n".join(out) + "\n")
        return

    for peer, cs in peers.items():
        out = ["import SshTrace.Observed", "",
               f"/-! Key exchanges with {peer}'s public SSH server, captured by",
               "tools/ssh_capture.py and generated by tools/ssh_to_lean.py. -/", "",
               f"namespace SshTrace.Real.{peer}", "open SshTrace Ssh.Observed", ""] + header
        for name, (cid, sid, packets) in cs:
            out.append(lean_capture(name, cid, sid, packets))
            if verdicts[(peer, name)]:
                out.append(f"theorem {name}_conforms : TraceConforms {name} := by decide +kernel\n")
            else:
                out.append(f"theorem {name}_rejected : ¬ TraceConforms {name} := by decide +kernel\n")
                if (peer, name) in relaxations:
                    need = relaxations[(peer, name)]
                    if sorted(need) != ["softwareVersionMinus"]:
                        raise ValueError(f"{peer}.{name}: least_of_rejected covers softwareVersionMinus only")
                    lst = "([" + ", ".join("." + r for r in need) + "] : List Relaxation)"
                    out.append(f"theorem {name}_observed : TraceObserved {lst} {name} := by decide +kernel\n")
                    out.append(f"theorem {name}_least : ∀ allowed, TraceObserved allowed {name} →\n"
                               "    ∀ r ∈ Relaxation.all, r ∈ allowed :=\n"
                               f"  least_of_rejected {name}_rejected\n")
        out.append(f"end SshTrace.Real.{peer}")
        (args.traces / f"{peer}.lean").write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
