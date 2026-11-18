"""Turn DNS relay captures (dns_relay.py JSON lines) into a Lean trace module.

Two steps, because each theorem states the verdict the kernel then checks:

  eval: write a Lean file that prints, for every record, whether each
        relation holds and which clauses fail.
  emit: write the trace module: the octets, and one theorem per relation
        stating the verdict printed by the eval step (proved by
        `decide +kernel`), plus the failing clauses of each rejection.

Every selected record becomes a trace, named after its line in the capture
file. A UDP query that got no reply keeps its query verdict, and the
missing reply is stated in its docstring.

Usage:
  python3 -I dns_to_lean.py eval OUT.lean MODULE SOURCE...
  python3 -I dns_to_lean.py emit OUT.lean MODULE VERDICTS SOURCE...

SOURCE is PATH:FIRST:LAST:PREFIX:CLIENT:SERVER, the lines FIRST..LAST
(1-based, inclusive, ordered by arrival time) of the JSON lines file PATH, named PREFIX followed by
the record number, written by CLIENT to SERVER (free text for the docstrings).
"""

import json
import socket
import sys

TYPES = {1: "A", 2: "NS", 5: "CNAME", 6: "SOA", 12: "PTR", 15: "MX", 16: "TXT", 28: "AAAA",
         33: "SRV", 43: "DS", 48: "DNSKEY", 65: "HTTPS", 252: "AXFR", 255: "ANY", 257: "CAA"}


def question(msg):
    """The first question of a message, as text, or a note why there is none."""
    if len(msg) < 12:
        return "no complete header (%d octets)" % len(msg)
    if (msg[4] << 8 | msg[5]) == 0:
        return "no question"
    labels, p = [], 12
    while p < len(msg) and 0 < msg[p] < 64:
        n = msg[p]
        labels.append(msg[p + 1:p + 1 + n].decode("ascii", "replace"))
        p += 1 + n
    p += 1
    if p + 4 > len(msg):
        return "truncated question"
    t = msg[p] << 8 | msg[p + 1]
    return "`%s. %s`" % (".".join(labels), TYPES.get(t, "TYPE%d" % t))


def flags(msg):
    if len(msg) < 4:
        return "-"
    words = []
    for bit, name in ((0x80, "qr"), (0x04, "aa"), (0x02, "tc"), (0x01, "rd")):
        if msg[2] & bit:
            words.append(name)
    for bit, name in ((0x80, "ra"), (0x40, "z"), (0x20, "ad"), (0x10, "cd")):
        if msg[3] & bit:
            words.append(name)
    return " ".join(words) if words else "none"


def frames(stream):
    out, p = [], 0
    while p + 2 <= len(stream):
        n = stream[p] << 8 | stream[p + 1]
        if p + 2 + n > len(stream):
            break
        out.append(stream[p + 2:p + 2 + n])
        p += 2 + n
    return out


def describe(m):
    if len(m) < 4:
        return "%s (%d octets)" % (question(m), len(m))
    return "%s, flags %s, header rcode %d" % (question(m), flags(m), m[3] & 15)


def load(sources):
    traces = []
    for src in sources:
        path, first, last, prefix, client, server = src.split(":", 5)
        with open(path) as f:
            records = sorted((json.loads(l) for l in f.read().splitlines()), key=lambda e: e["start"])
        for n in range(int(first), int(last) + 1):
            e = records[n - 1]
            t = {"id": "%s%02d" % (prefix, n), "transport": e["transport"]}
            if e["transport"] == "udp":
                q = bytes.fromhex(e["query"])
                t["q"] = q
                t["r"] = bytes.fromhex(e["response"]) if e["response"] is not None else None
                t["ends"] = [e["query_src"], e["query_dst"]] + (
                    [e["reply_src"], e["reply_dst"]] if t["r"] is not None else [])
                extra = len(e.get("replies", [])) - 1
                doc = "%s to %s over UDP (record %d by arrival): query %s; " % (client, server, n, describe(q))
                if t["r"] is None:
                    doc += "no reply (%s)." % e.get("error", "none")
                else:
                    doc += "reply %s." % describe(t["r"])
                    if extra > 0:
                        doc += " %d further datagrams arrived on the socket." % extra
            else:
                chunks = [(d, bytes.fromhex(h)) for d, h in e["events"]]
                t["chunks"] = chunks
                cs = b"".join(c for d, c in chunks if d == "c2s")
                ss = b"".join(c for d, c in chunks if d == "s2c")
                qs, rs = frames(cs), frames(ss)
                doc = "%s to %s over TCP (record %d by arrival): %d complete queries, %d complete replies" % (
                    client, server, n, len(qs), len(rs))
                if qs:
                    doc += "; first query %s" % describe(qs[0])
                if rs:
                    doc += "; first reply %s" % describe(rs[0])
                doc += "."
            t["doc"] = doc
            traces.append(t)
    return traces


def lean_bytes(b):
    rows = []
    for i in range(0, len(b), 16):
        rows.append(", ".join("0x%02x" % x for x in b[i:i + 16]))
    return "[" + ",\n  ".join(rows) + "]"


def endpoint(e):
    return "⟨%s, %d⟩" % (lean_bytes(socket.inet_aton(e[0])), e[1])


def relations(t):
    """(name, relation, clause report, relation on the capture with AD and CD cleared)."""
    i = t["id"]
    if t["transport"] == "udp":
        q, mq = "%sQuery" % i, "(clearAdCd %sQuery)" % i
        out = [("query", "QueryConforms " + q, "queryFailures " + q, "QueryConforms " + mq)]
        if t["r"] is not None:
            r, mr = "%sReply" % i, "(clearAdCd %sReply)" % i
            ends = " ".join("%s%s" % (i, n) for n in ("QuerySrc", "QueryDst", "ReplySrc", "ReplyDst"))
            out.append(("reply", "UdpAnswerConforms %s %s" % (q, r), "udpAnswerFailures %s %s" % (q, r),
                        "UdpAnswerConforms %s %s" % (mq, mr)))
            out.append(("match", "UdpReplyMatches %s %s %s" % (q, r, ends),
                        "udpMatchFailures %s %s %s" % (q, r, ends), None))
        return out
    c = "%sChunks" % i
    return [("client", "TcpClientConforms " + c, "tcpClientFailures " + c, None),
            ("server", "TcpServerConforms " + c, "tcpServerFailures " + c, None)]


def data(t, out):
    i = t["id"]
    out.write("/-- %s -/\n" % t["doc"])
    if t["transport"] == "udp":
        out.write("def %sQuery : Bytes :=\n  %s\n\n" % (i, lean_bytes(t["q"])))
        if t["r"] is not None:
            out.write("def %sReply : Bytes :=\n  %s\n\n" % (i, lean_bytes(t["r"])))
        for name, e in zip(("QuerySrc", "QueryDst", "ReplySrc", "ReplyDst"), t["ends"]):
            out.write("def %s%s : Endpoint := %s\n" % (i, name, endpoint(e)))
        out.write("\n")
        return
    out.write("def %sChunks : List (Dir × Bytes) := [\n" % i)
    out.write(",\n".join("  (.%s, %s)" % (d, lean_bytes(c)) for d, c in t["chunks"]))
    out.write("]\n\n")


def main():
    mode, out_path, module = sys.argv[1], sys.argv[2], sys.argv[3]
    if mode == "eval":
        traces = load(sys.argv[4:])
        with open(out_path, "w") as out:
            out.write("import DnsTrace.Diagnose\n\nnamespace %s\nopen Dns DnsTrace\n\n" % module)
            for t in traces:
                data(t, out)
                for name, rel, why, masked in relations(t):
                    m = "{decide (%s)}" % masked if masked else "none"
                    out.write('#eval IO.println s!"%s %s {decide (%s)} %s '
                              '{(repr (%s)).pretty 100000}"\n' % (t["id"], name, rel, m, why))
            out.write("\nend %s\n" % module)
        return
    verdicts = {}
    with open(sys.argv[4]) as f:
        for line in f:
            parts = line.rstrip("\n").split(" ", 4)
            if len(parts) == 5:
                verdicts[(parts[0], parts[1])] = (parts[2] == "true", parts[3], parts[4])
    traces = load(sys.argv[5:])
    with open(out_path, "w") as out:
        out.write("import DnsTrace.Diagnose\n\n")
        out.write("/-! Captured DNS exchanges and their verdicts (generated by tools/dns_to_lean.py). -/\n\n")
        out.write("namespace %s\nopen Dns DnsTrace\n\n" % module)
        for t in traces:
            data(t, out)
            for name, rel, why, masked in relations(t):
                ok, masked_ok, failures = verdicts[(t["id"], name)]
                if ok:
                    out.write("theorem %s_%s : %s := by decide +kernel\n\n" % (t["id"], name, rel))
                    continue
                out.write("theorem %s_%s : ¬ %s := by decide +kernel\n\n" % (t["id"], name, rel))
                out.write("theorem %s_%s_clauses : %s =\n    %s := by decide +kernel\n\n"
                          % (t["id"], name, why, failures))
                if masked:
                    out.write("theorem %s_%s_without_ad_cd : %s%s := by decide +kernel\n\n"
                              % (t["id"], name, "" if masked_ok == "true" else "¬ ", masked))
        out.write("end %s\n" % module)


main()
