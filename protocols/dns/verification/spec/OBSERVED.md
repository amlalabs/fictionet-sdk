# Observed deviations: candidates for an Observed relation

Real DNS traffic, trace checked against `DnsProtoSpec.lean` on 2026-11-18,
shows these implementations departing from an RFC requirement. Each entry
is a candidate for an Observed relation: what a real peer does, stated next
to the RFC rule it breaks, so that a model of the peer can allow it. The
relation itself is not written yet.

The captures are in the trace check data (`tracecheck-data/dns3`, one JSON
line per exchange, recorded by a relay between the client and the server).

## Cloudflare 1.1.1.1 answers EDNS version 1 with NOERROR

- Implementation: the Cloudflare public resolver at 1.1.1.1 (no version
  published), queried 2026-11-18.
- Behavior: a query whose OPT record carries VERSION 1 gets RCODE NOERROR
  and the answer, with an OPT record of VERSION 0. Google 8.8.8.8, Quad9
  9.9.9.9 and BIND 9.20.29 answer the same query with BADVERS (extended
  RCODE 1, header RCODE 0).
- RFC: RFC 6891 section 6.1.3: "If a responder does not implement the
  VERSION level of the request, then it MUST respond with RCODE=BADVERS."
  The spec states it in `ResponseTo`.

## BIND 9.20.29 clears RD in a NOTIMP reply to OPCODE 2

- Implementation: BIND 9.20.29 (`named`), authoritative only (`recursion
  no`).
- Behavior: a STATUS query (OPCODE 2) with RD set gets NOTIMP (RCODE 4)
  with OPCODE 2 copied and RD clear.
- RFC: RFC 1035 section 4.1.1, RD: "this bit may be set in a query and is
  copied into the response." The spec states it in `ResponseTo`.

## dig 9.20.29 sends EDNS version 1 without implementing it

- Implementation: dig 9.20.29 with `+edns=1`.
- Behavior: the query carries an OPT record with VERSION 1. dig implements
  EDNS version 0 only; the option exists to test how servers negotiate.
- RFC: RFC 6891 section 6.1.3: VERSION "Indicates the implementation level
  of the setter"; section 7: an OPT record in a request indicates that the
  requestor fully implements the given version of EDNS. The spec states it
  in `QuerySenderRules`.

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
