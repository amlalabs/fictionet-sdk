# Where Fictionet's DNS departs from, or chooses within, the RFCs

The spec in `Dns/Spec/` states the RFCs. This file lists every place the
implementation in `crates/engines/dns` knowingly does something the RFC text does not
require, or picks one reading of text that allows several. Real peers'
deviations are in `OBSERVED.md`, not here.

Each entry: what the implementation does, the RFC text, which kind of entry it
is, why, and whether it is meant to go away.

Kinds:
- **Departs:** behavior the RFC text does not allow.
- **Adds a limit:** a bound or extra rule the RFC does not state.
- **Chooses:** the RFC leaves the behavior open; this is the option taken.
- **Reads:** the RFC text is ambiguous; this is the reading the spec and the
  implementation share.

## Minimal ANY over UDP

- **Does:** when a `QTYPE = ANY` query arrives over UDP and reaches a terminal
  in-zone name or wildcard that owns records, the responder returns one
  complete RRset rather than every RRset owned by the name. It is the first
  held at that name. When a reply with it would have more records than a reply
  may have, counting the records that the rules require beside it, the
  responder tries the name's RRsets from the lowest TYPE up and returns the
  first that fits. When it has tried every TYPE that it holds and found no room,
  the reply is SERVFAIL. Over TCP it still returns every RRset.
- **RFC 8482 section 4.1 and section 4.4:** RFC 1034 section 4.3.2 step 3a
  copies every RR matching `QTYPE`. RFC 8482 section 4.1 explicitly allows a
  responder to answer `QTYPE = ANY` with a subset of at least one RRset
  (matching BIND's `minimal-any`), and RFC 8482 section 4.4 allows responders
  to behave differently over TCP by returning the full set. Section 4.1 also
  says: "Where multiple RRsets exist, the responder SHOULD choose a small
  subset of those available to reduce the amplification potential of the
  response." One RRset is a small subset, but the responder does not look for
  the smallest one. BIND's `minimal-any` does not either: it returns the first
  RRset that it finds.
- **Kind:** Chooses (RFC 8482 updates `QTYPE = ANY` handling to permit minimal
  responses; the spec parameterizes `ZoneAnswerComplete` and
  `ZoneWildcardRules` with `minimalAny`, enabled only over UDP when
  `Responder.minimalAnyOnUdp = true`).
- **Why:** prevents UDP amplification from small spoofed `ANY` queries while
  preserving full `ANY` answers over TCP.
- **Goes away:** no.

## NXDOMAIN for a blocked name

- **Does:** a query for a name at or below one that the program blocked, and in
  no zone that the server has, gets NXDOMAIN with AA clear, and with the
  Extended DNS Error 15, "Blocked" (RFC 8914), when the query has an OPT
  record. Every other name outside the zones gets REFUSED. So does a blocked
  one when the query asks for a zone transfer (AXFR or IXFR), or for a class
  that no data has: 0 and 65535 (reserved), NONE (254) or ANY (255). NSD and
  Knot refuse 0, 254 and 65535 too; no RFC names an RCODE for them. The
  statement about these answers is about a reply that the server gives; it
  does not say that there is one. A blocked name in a
  served zone is answered as the zone answers it: a wildcard, a DNAME or a cut
  above it wins over the block.
- **RFC 1035 section 4.1.1:** "Name Error - Meaningful only for responses from
  an authoritative name server, this code signifies that the domain name
  referenced in the query does not exist."
- **Kind:** Departs (the server is no authority for the name; the spec's
  `NameMissing` allows it only for the names in `Responder.blocked`).
- **Why:** the client stops asking. REFUSED would send it to the next server.
- **Goes away:** no.

## No small reply to a message cut inside its OPT record

- **Does:** `Server::answer_truncated`, the small reply for rate limiting, says
  nothing to a message that ends inside its OPT record and is shorter than the
  reply it would get: FORMERR with the question and a whole OPT record.
  `Server::answer` gives that reply.
- **RFC 6891 section 7:** "If there is a problem with processing the OPT record
  itself, such as an option value that is badly formatted or that includes
  out-of-range values, a FORMERR MUST be returned. If this occurs, the response
  MUST include an OPT record."
- **Kind:** Departs (the statement `Shortened` allows it only for a message
  that does not decode and is shorter than the reply).
- **Why:** a UDP reply must never be longer than the query, since the sender's
  address may be forged and the reply then goes to someone else. A FORMERR
  without an OPT record would fit, and BIND and NSD send one, but it tells the
  client that the server has no EDNS; the RFC asks for the record "to allow the
  requestor to distinguish" the two.
- **Goes away:** no.

## NOTIMP comes before what an unknown OPCODE's message holds

- **Does:** a message with an OPCODE other than QUERY gets NOTIMP, also when
  what follows its header would be two OPT records in a query. A QUERY with
  two OPT records gets FORMERR.
- **RFC 6891 section 6.1.1:** "If a query message with more than one OPT RR is
  received, a FORMERR (RCODE=1) MUST be returned."
- **RFC 8906 section 3.1.4:** "NOTIMP is the expected rcode to an unknown or
  unimplemented opcode", and "there is no requirement that anything other than
  the DNS header match".
- **Kind:** Reads (with an OPCODE the server does not know, it cannot know that
  the rest of the message holds OPT records; the spec's `UndecodedReply` and
  the implementation share this reading).
- **Why:** NOTIMP tells the sender what is wrong. NSD answers so too; BIND and
  Knot read the records first and answer FORMERR.
- **Goes away:** no.

## The CD bit is copied into an authoritative response

- **Does:** every response has the CD bit of its query, authoritative ones too.
- **RFC 4035 section 3:** "a security-aware name server MUST copy the CD bit
  from a query into the corresponding response".
- **RFC 4035 section 3.1.6:** "A security-aware name server SHOULD clear the CD
  bit when composing an authoritative response."
- **Kind:** Reads (the RFC disagrees with itself; the spec's `CdCopied` and the
  implementation follow the MUST).
- **Why:** a MUST binds more than a SHOULD.
- **Goes away:** no.
