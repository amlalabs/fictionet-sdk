"""Turn DNS relay captures (dns_relay.py JSON lines) into a Lean trace module.

Two steps, because each theorem states the verdict the kernel then checks:

  eval: write a Lean file that prints, for every exchange, whether each
        relation holds and which clauses fail.
  emit: write the trace module: the octets, and one theorem per relation
        stating the verdict printed by the eval step (proved by
        `decide +kernel`), plus the failing clauses of each rejection.

Usage:
  python3 -I dns_to_lean.py eval OUT.lean MODULE SOURCE...
  python3 -I dns_to_lean.py emit OUT.lean MODULE VERDICTS SOURCE...

SOURCE is PATH:FIRST:LAST:PREFIX:CLIENT:SERVER, the lines FIRST..LAST
(1-based, inclusive) of the JSON lines file PATH, named PREFIX01, PREFIX02,
..., written by CLIENT to SERVER (free text for the docstrings).
"""

import json
import sys

TYPES = {1: "A", 2: "NS", 5: "CNAME", 6: "SOA", 12: "PTR", 15: "MX", 16: "TXT", 28: "AAAA",
         33: "SRV", 43: "DS", 48: "DNSKEY", 65: "HTTPS", 252: "AXFR", 255: "ANY", 257: "CAA"}


def question(msg):
    """The first question of a message, as text, or None."""
    if len(msg) < 12 or (msg[4] << 8 | msg[5]) == 0:
        return None
    labels, p = [], 12
    while p < len(msg) and msg[p] != 0 and msg[p] < 64:
        n = msg[p]
        labels.append(msg[p + 1:p + 1 + n].decode("ascii", "replace"))
        p += 1 + n
    p += 1
    if p + 4 > len(msg):
        return None
    t = msg[p] << 8 | msg[p + 1]
    return "%s. %s" % (".".join(labels), TYPES.get(t, "TYPE%d" % t))


def tcp_messages(stream):
    out, p = [], 0
    while p + 2 <= len(stream):
        n = stream[p] << 8 | stream[p + 1]
        out.append(stream[p + 2:p + 2 + n])
        p += 2 + n
    return out


def flags(msg):
    words = []
    b2, b3 = msg[2], msg[3]
    for bit, name in ((0x80, "qr"), (0x04, "aa"), (0x02, "tc"), (0x01, "rd")):
        if b2 & bit:
            words.append(name)
    for bit, name in ((0x80, "ra"), (0x40, "z"), (0x20, "ad"), (0x10, "cd")):
        if b3 & bit:
            words.append(name)
    return " ".join(words) if words else "none"


def load(sources):
    traces = []
    for src in sources:
        path, first, last, prefix, client, server = src.split(":", 5)
        with open(path) as f:
            lines = f.read().splitlines()[int(first) - 1:int(last)]
        for i, line in enumerate(lines, 1):
            e = json.loads(line)
            if e["response"] is None:
                continue
            q, r = bytes.fromhex(e["query"]), bytes.fromhex(e["response"])
            first_q = tcp_messages(q)[0] if e["transport"] == "tcp" else q
            first_r = (tcp_messages(r) or [b""])[0] if e["transport"] == "tcp" else r
            doc = "%s to %s over %s: `%s`, query flags %s, reply flags %s, header rcode %d." % (
                client, server, e["transport"].upper(), question(first_q),
                flags(first_q), flags(first_r) if len(first_r) >= 12 else "-",
                (first_r[3] & 15) if len(first_r) >= 12 else -1)
            traces.append({"id": "%s%02d" % (prefix, i), "transport": e["transport"],
                           "q": q, "r": r, "doc": doc})
    return traces


def lean_bytes(b):
    rows = []
    for i in range(0, len(b), 16):
        rows.append(", ".join("0x%02x" % x for x in b[i:i + 16]))
    return "[" + ",\n  ".join(rows) + "]"


def relations(t):
    """(name, relation, clause report, relation on the capture with AD and CD cleared)."""
    i = t["id"]
    if t["transport"] == "udp":
        q, r, mq, mr = "%sQuery" % i, "%sReply" % i, "(clearAdCd %sQuery)" % i, "(clearAdCd %sReply)" % i
        return [("query", "QueryConforms " + q, "queryFailures " + q, "QueryConforms " + mq),
                ("reply", "UdpAnswerConforms %s %s" % (q, r), "udpAnswerFailures %s %s" % (q, r),
                 "UdpAnswerConforms %s %s" % (mq, mr))]
    q, r = "%sQuery" % i, "%sReply" % i
    mq, mr = "(clearAdCdTcp %sQuery)" % i, "(clearAdCdTcp %sReply)" % i
    return [("query", "TcpQueriesConform " + q, "tcpQueryFailures " + q, "TcpQueriesConform " + mq),
            ("reply", "TcpAnswersConform %s %s" % (q, r), "tcpAnswerFailures %s %s" % (q, r),
             "TcpAnswersConform %s %s" % (mq, mr))]


def header(module, out):
    out.write("import DnsTrace.Diagnose\n\n")


def data(t, out):
    out.write("/-- %s -/\n" % t["doc"])
    out.write("def %sQuery : Bytes :=\n  %s\n\n" % (t["id"], lean_bytes(t["q"])))
    out.write("def %sReply : Bytes :=\n  %s\n\n" % (t["id"], lean_bytes(t["r"])))


def main():
    mode, out_path, module = sys.argv[1], sys.argv[2], sys.argv[3]
    if mode == "eval":
        traces = load(sys.argv[4:])
        with open(out_path, "w") as out:
            header(module, out)
            out.write("namespace %s\nopen Dns DnsTrace\n\n" % module)
            for t in traces:
                data(t, out)
                for name, rel, why, masked in relations(t):
                    out.write('#eval IO.println s!"%s %s {decide (%s)} {decide (%s)} '
                              '{(repr (%s)).pretty 100000}"\n' % (t["id"], name, rel, masked, why))
            out.write("\nend %s\n" % module)
        return
    verdicts = {}
    with open(sys.argv[4]) as f:
        for line in f:
            parts = line.rstrip("\n").split(" ", 4)
            if len(parts) == 5:
                verdicts[(parts[0], parts[1])] = (parts[2] == "true", parts[3] == "true", parts[4])
    traces = load(sys.argv[5:])
    with open(out_path, "w") as out:
        header(module, out)
        out.write("/-! Captured DNS exchanges and their verdicts (generated by tools/dns_to_lean.py). -/\n\n")
        out.write("namespace %s\nopen Dns DnsTrace\n\n" % module)
        for t in traces:
            data(t, out)
            for name, rel, why, masked in relations(t):
                ok, masked_ok, failures = verdicts[(t["id"], name)]
                if ok:
                    out.write("theorem %s_%s : %s := by decide +kernel\n\n" % (t["id"], name, rel))
                else:
                    out.write("theorem %s_%s : ¬ %s := by decide +kernel\n\n" % (t["id"], name, rel))
                    out.write("theorem %s_%s_clauses : %s =\n    %s := by decide +kernel\n\n"
                              % (t["id"], name, why, failures))
                    out.write("theorem %s_%s_without_ad_cd : %s%s := by decide +kernel\n\n"
                              % (t["id"], name, "" if masked_ok else "¬ ", masked))
        out.write("end %s\n" % module)


main()
