# Observed deviations and the Observed relation

The captures, trace checks and capture tools this file names under
`specs/` and `tools/` are not in this repository.

Real DNS traffic, trace checked against `DnsProtoSpec.lean`, shows these
implementations departing from an RFC requirement. Each entry states what a
real peer does next to the RFC rule it breaks, so that a model of the peer
can allow it.

`DnsObserved.lean` states the Observed relation. `Dns.Observed.Relaxation`
names each departure a model of a real responder may allow, and
`ObservedResponseTo allowed` is `ResponseTo` with exactly the clauses those
relaxations weaken. With no relaxation it is `ResponseTo`
(`observedResponseTo_nil`). The protocol spec never imports it.
`specs/tracecheck/DnsTrace/Observed.lean` checks
the captured replies against it: each reply below that has a relaxation
keeps its RFC rejection theorem and is accepted with exactly its named
relaxation. Entries marked "no relaxation" are recorded only.

The captures are in two sets. The first (2026-11-18) is in the trace check
data (`tracecheck-data/dns3`, one JSON line per exchange, recorded by a
relay between the client and the server); its traces are
`specs/tracecheck/DnsTrace/Traces/{Cloudflare,Google,Quad9,Bind}.lean`. The
second (2026-11-19) was taken with dig 9.18.39 on a host in the eastern United States
(Linux 7.0), with tcpdump on the interface and transmit checksum offload
off (`tools/dns_capture_real.sh`, converted by `tools/dns_pcap.py`); its
traces are `specs/tracecheck/DnsTrace/Traces/Real/*.lean`.

## Cloudflare 1.1.1.1 answers EDNS version 1 with NOERROR

- Implementation: the Cloudflare public resolver at 1.1.1.1 (no version
  published), queried 2026-11-18 and again 2026-11-19 from the eastern
  United States.
- Behavior: a query whose OPT record carries VERSION 1 gets RCODE NOERROR
  and the answer, with an OPT record of VERSION 0. Google 8.8.8.8, Quad9
  9.9.9.9 and BIND 9.20.29 answer the same query with BADVERS (extended
  RCODE 1, header RCODE 0).
- RFC: RFC 6891 section 6.1.3: "If a responder does not implement the
  VERSION level of the request, then it MUST respond with RCODE=BADVERS."
  The spec states it in `ResponseTo`.
- Traces: `DnsTrace.Traces.Cloudflare.cf17` (2026-11-18) and
  `DnsTrace.Traces.Real.Cloudflare4.rcf126` (2026-11-19, `example.com. A`):
  rejected by `cf17_reply` and `rcf126_reply`, clause `replyVersionRcode`.
- Relaxation: `badversNotSent`, limited to the NOERROR answer seen.
  Accepted by `cf17_reply_observed` and `rcf126_reply_observed`.

## Google 8.8.8.8 omits OPT from its DDR reply

- Implementation: Google Public DNS at 8.8.8.8 (no version published),
  queried 2026-11-19 from the eastern United States.
- Behavior: the query `_dns.resolver.arpa. SVCB` (RFC 9462 DDR) with an OPT
  record (VERSION 0, payload 1232, a COOKIE option) gets a reply with AA
  set, two SVCB answers, four A and AAAA additionals, and no OPT record.
  Cloudflare 1.1.1.1 and Quad9 9.9.9.9 include OPT in their reply to the
  same query.
- RFC: RFC 6891 section 7: "If an OPT record is present in a received
  request, compliant responders MUST include an OPT record in their
  respective responses." The spec states it in `ResponseTo`.
- Trace: `DnsTrace.Traces.Real.Google3.rgg91`: rejected by `rgg91_reply`,
  clause `replyOptMissing`.
- Relaxation: `optOmittedForDdr`, limited to queries whose question names
  `_dns.resolver.arpa` (`DdrQuery`). Accepted by `rgg91_reply_observed`.

## BIND 9.20.29 clears RD in a NOTIMP reply to OPCODE 2

- Implementation: BIND 9.20.29 (`named`), authoritative only (`recursion
  no`).
- Behavior: a STATUS query (OPCODE 2) with RD set gets NOTIMP (RCODE 4)
  with OPCODE 2 copied and RD clear.
- RFC: RFC 1035 section 4.1.1, RD: "this bit may be set in a query and is
  copied into the response." The spec states it in `ResponseTo`.
- Trace: `DnsTrace.Traces.Bind.bind20`.

## dig sends EDNS version 1 without implementing it

- Implementation: dig 9.20.29 and dig 9.18.39, with `+edns=1`.
- Behavior: the query carries an OPT record with VERSION 1. dig implements
  EDNS version 0 only; the option exists to test how servers negotiate.
- RFC: RFC 6891 section 6.1.3: VERSION "Indicates the implementation level
  of the setter"; section 7: an OPT record in a request indicates that the
  requestor fully implements the given version of EDNS. The spec states it
  in `QuerySenderRules`.
- Traces: `DnsTrace.Traces.Cloudflare.cf17`, `Google.gg17` and
  `Quad9.q917` (dig 9.20.29); `DnsTrace.Traces.Real.Cloudflare4.rcf126`,
  `Google4.rgg126` and `Quad94.rq9126` (dig 9.18.39). Each query is
  rejected, clause `queryVersion`.
- No relaxation: the queries are a deliberate BADVERS probe, not traffic a
  modeled requestor sends.

## BIND 9.20.29 sets AD on a truncated non-EDNS reply from an unsigned zone

- Implementation: BIND 9.20.29 (`named`), primary for an unsigned zone
  loaded from a file, with `dnssec-validation no` and `recursion no`.
- Behavior: a query without OPT, with AD set (as dig sets it), for a TXT
  RRset too large for 512 octets gets a reply with AA, TC and AD set. The
  same query with OPT gets a reply with AD clear.
- RFC: RFC 4035 section 3.1.6: "A security-aware name server MUST NOT set
  the AD bit in a response unless the name server considers all RRsets in
  the Answer and Authority sections of the response to be authentic. A
  security-aware name server's local policy MAY consider data from an
  authoritative zone to be authentic without further validation. However,
  the name server MUST NOT do so unless the name server obtained the
  authoritative zone via secure means (such as a secure zone transfer
  mechanism) and MUST NOT do so unless this behavior has been configured
  explicitly." The zone is unsigned, was read from a local file, and no
  such policy is configured. The spec states the rule in `AdResponseRule`
  and `AuthenticByPolicy`, applied to a non-validating server by
  `ServerResponseRules (fun _ => False)`. The capture (BIND record 16) breaks
  it: `DnsTrace.Traces.Bind.bind16_reply_breaks_ad_rule` in
  `specs/tracecheck/DnsTrace/AdRule.lean`.

## Google 8.8.8.8 never answers ANY over TCP

- Implementation: Google Public DNS at 8.8.8.8 (no version published),
  queried 2026-11-19 from the eastern United States by dig 9.18.39, which
  sends ANY over TCP.
- Behavior: for `cloudflare.com. ANY` and `example.com. ANY`, the server
  acknowledges the query, sends no reply, and closes its end with FIN 2 s
  later. Cloudflare 1.1.1.1 and Quad9 9.9.9.9 answer the same queries.
- RFC: RFC 1035 section 4.2.2: "The server should assume that the client
  will initiate connection closing, and should delay closing its end of the
  connection until all outstanding client requests have been satisfied."
  RFC 7766 section 6.2.4: "DNS servers can close the connection if the idle
  timeout set by local policy is exceeded", and section 3 defines a session
  with a query not yet answered as not idle. RFC 8482 section 4 lists the
  smaller answers a responder may give to ANY; leaving it unanswered is not
  among them.
- Traces: `DnsTrace.Traces.Real.Google4.rgg132` and `rgg133`. Both are
  accepted (`TcpServerConforms`): a missing reply breaks no wire relation.
- No relaxation: the spec states no TCP server liveness relation, so there
  is no clause to weaken. A liveness check would reject these traces.

## Quad9 9.9.9.9 closes TCP connections with a query outstanding

- Implementation: Quad9 at 9.9.9.9 (no version published), queried
  2026-11-19 from the eastern United States by dig 9.18.39.
- Behavior: on three connections the server sends FIN within 2 ms of
  receiving a query, without replying to it: the TCP retry of
  `cloudflare.com. TXT` after a truncated UDP reply, `. DNSKEY` with
  `+dnssec +tcp`, and the `+keepopen` connection, which the server closed
  after answering the first query with the second outstanding (dig sent it
  again on a new connection, which the server answered). Cloudflare
  1.1.1.1 and Google 8.8.8.8 answer the same queries.
- RFC: RFC 1035 section 4.2.2 and RFC 7766 section 6.2.4, as for the Google
  entry above.
- Traces: `DnsTrace.Traces.Real.Quad92.rq962`, `Quad94.rq9135` and
  `Quad94.rq9136` (retry `rq9137`). All are accepted
  (`TcpServerConforms`).
- No relaxation: as for the Google entry, the spec has no liveness
  relation to weaken.
