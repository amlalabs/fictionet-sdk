"""Turn an HTTP/2 capture into a Lean trace module.

A capture is one connection recorded by h2tap (the client-to-server and
server-to-client octets) together with curl's own trace log of that run
(`curl -v --trace-config all`), whose transport lines give the lengths of
curl's sends and receives in curl's own order. Splitting the recorded byte
streams at those lengths gives exactly what curl sent and received, in the
order it did so; each complete frame becomes one observation at the point
its last octet was sent or received.

Usage:
  python3 -I h2_to_lean.py eval OUT.lean MODULE CAPTURE...
  python3 -I h2_to_lean.py emit OUT.lean MODULE VERDICTS CAPTURE...

CAPTURE is NAME:TAPLOG:LINE:CURLLOG:DOC (LINE is 1-based in TAPLOG).
"""

import json
import re
import sys

MAGIC = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"
TCP_IO = re.compile(r"\[TCP\] (send|recv)\(len=\d+\) -> 0, (\d+)")
SSL_RECV = re.compile(r"\[SSL\] ossl_recv\(len=\d+\) -> 0, (\d+)")
SSL_SEND = re.compile(r"\[SSL\] ossl_bio_cf_out_write\(len=\d+\) -> 0, (\d+)")
# TLS 1.3 record overhead: 5 octets of header, 1 of inner content type and a
# 16-octet AEAD tag. The relay's TLS side always negotiates TLS 1.3.
TLS13_OVERHEAD = 22


def chunks(curl_log, layer):
    """curl's transport operations in its own order: (send|recv, octets)."""
    out = []
    connected = False
    for line in open(curl_log, errors="replace"):
        if layer == "TCP":
            m = TCP_IO.search(line)
            if m and int(m.group(2)) > 0:
                out.append((m.group(1), int(m.group(2))))
            continue
        if "[SSL] ossl_connect, done" in line:
            connected = True
        if not connected:
            continue
        m = SSL_RECV.search(line)
        if m and int(m.group(1)) > 0:
            out.append(("recv", int(m.group(1))))
        m = SSL_SEND.search(line)
        if m:
            out.append(("send", int(m.group(1)) - TLS13_OVERHEAD))
    return out


def observations(c2s, s2c, io):
    # curl closes the connection when it exits, after its trace log ends
    # (a GOAWAY), so octets past the last logged send are its last send.
    logged = sum(n for kind, n in io if kind == "send")
    if logged < len(c2s):
        io = io + [("send", len(c2s) - logged)]
    sent_at, recv_at = 0, 0
    sbuf, rbuf = b"", b""
    obs = []
    magic_seen = False
    for kind, n in io:
        if kind == "send":
            if sent_at == len(c2s):
                # Records after the last application octet: the TLS
                # close_notify alert, which carries no HTTP/2 octets.
                assert n == 2, "a send after the recorded client stream ended"
                continue
            sbuf += c2s[sent_at:sent_at + n]
            sent_at += n
            if not magic_seen and len(sbuf) >= len(MAGIC):
                assert sbuf.startswith(MAGIC), "client stream does not start with the magic"
                sbuf = sbuf[len(MAGIC):]
                magic_seen = True
            if not magic_seen:
                continue
            while len(sbuf) >= 9:
                length = int.from_bytes(sbuf[:3], "big")
                if len(sbuf) < 9 + length:
                    break
                obs.append(("sent", sbuf[:9 + length]))
                sbuf = sbuf[9 + length:]
        else:
            rbuf += s2c[recv_at:recv_at + n]
            recv_at += n
            while len(rbuf) >= 9:
                length = int.from_bytes(rbuf[:3], "big")
                if len(rbuf) < 9 + length:
                    break
                obs.append(("received", rbuf[:9 + length]))
                rbuf = rbuf[9 + length:]
    assert sent_at == len(c2s), "curl's sends (%d) differ from the recorded stream (%d)" % (sent_at, len(c2s))
    assert recv_at <= len(s2c) and s2c[:recv_at] == s2c[:recv_at]
    return obs, len(s2c) - recv_at, len(sbuf), len(rbuf)


FRAME_TYPES = ["DATA", "HEADERS", "PRIORITY", "RST_STREAM", "SETTINGS", "PUSH_PROMISE", "PING",
               "GOAWAY", "WINDOW_UPDATE", "CONTINUATION"]


def describe(kind, bs):
    t = bs[3]
    name = FRAME_TYPES[t] if t < len(FRAME_TYPES) else "type %d" % t
    sid = int.from_bytes(bs[5:9], "big") & 0x7FFFFFFF
    return "%s %s stream %d flags 0x%02x length %d" % (kind, name, sid, bs[4], len(bs) - 9)


def lean_bytes(b):
    if len(b) <= 256:
        return "[" + ", ".join("0x%02x" % x for x in b) + "]"
    # Long frames as a flattened list of 256-octet pieces: one long list
    # literal exceeds the elaborator's recursion limit.
    pieces = [b[i:i + 256] for i in range(0, len(b), 256)]
    return "(List.flatten [\n    " + ",\n    ".join(lean_bytes(p) for p in pieces) + "])"


def load(specs):
    caps = []
    for spec in specs:
        name, tap, line, curl_log, doc = spec.split(":", 4)
        e = json.loads(open(tap).read().splitlines()[int(line) - 1])
        c2s, s2c = bytes.fromhex(e["c2s"]), bytes.fromhex(e["s2c"])
        layer = "SSL" if any("ossl_connect, done" in l for l in open(curl_log, errors="replace")) else "TCP"
        obs, unread, spart, rpart = observations(c2s, s2c, chunks(curl_log, layer))
        caps.append({"name": name, "doc": doc, "obs": obs, "unread": unread, "magic": c2s[:24],
                     "partial": (spart, rpart)})
    return caps


def data(c, out):
    rows = []
    for i, (kind, bs) in enumerate(c["obs"]):
        frame = "%sFrame%02d" % (c["name"], i)
        out.write("/-- %s -/\ndef %s : Bytes :=\n  %s\n\n" % (describe(kind, bs), frame, lean_bytes(bs)))
        rows.append("  .%s %s" % (kind, frame))
    out.write("/-- %s %d frames; %d octets the server sent were never read by the client. -/\n"
              % (c["doc"], len(c["obs"]), c["unread"]))
    out.write("def %s : List Obs := [\n" % c["name"])
    out.write(",\n".join(rows))
    out.write("]\n\n")
    out.write("def %sMagic : Bytes := %s\n\n" % (c["name"], lean_bytes(c["magic"])))


def main():
    mode, out_path, module = sys.argv[1], sys.argv[2], sys.argv[3]
    if mode == "eval":
        caps = load(sys.argv[4:])
        with open(out_path, "w") as out:
            out.write("import H2Trace.Diagnose\n\nset_option maxRecDepth 200000\n\nnamespace %s\nopen Http2 H2Trace\n\n" % module)
            for c in caps:
                data(c, out)
                out.write('#eval IO.println s!"%s {check (Conn.init .client) %s} '
                          '{(repr (firstFailure (Conn.init .client) %s 0)).pretty 100000}"\n\n'
                          % (c["name"], c["name"], c["name"]))
            out.write("end %s\n" % module)
        return
    verdicts = {}
    for line in open(sys.argv[4]):
        parts = line.rstrip("\n").split(" ", 2)
        if len(parts) == 3:
            verdicts[parts[0]] = (parts[1] == "true", parts[2])
    caps = load(sys.argv[5:])
    with open(out_path, "w") as out:
        out.write("import H2Trace.Diagnose\nimport H2Trace.Complete\n\nset_option maxRecDepth 200000\n\n")
        out.write("/-! Captured HTTP/2 connections and their verdicts (generated by tools/h2_to_lean.py). -/\n\n")
        out.write("namespace %s\nopen Http2 H2Trace\n\n" % module)
        for c in caps:
            data(c, out)
            out.write("theorem %s_magic : %sMagic = clientMagic := by decide +kernel\n\n"
                      % (c["name"], c["name"]))
            ok, why = verdicts[c["name"]]
            if ok:
                out.write("theorem %s_conforms : ClientConforms %s :=\n"
                          "  check_sound _ _ (by decide +kernel)\n\n" % (c["name"], c["name"]))
            else:
                out.write("theorem %s_rejected : ¬ ClientConforms %s :=\n  rejects (by decide +kernel) (by decide +kernel)\n\n"
                          % (c["name"], c["name"]))
                out.write("theorem %s_failure : firstFailure (Conn.init .client) %s 0 =\n    %s := by decide +kernel\n\n"
                          % (c["name"], c["name"], why))
        out.write("end %s\n" % module)


main()
