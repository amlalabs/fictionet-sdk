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
  complete RRset (the first held at that name) rather than every RRset owned by
  the name. Over TCP it still returns every RRset.
- **RFC 8482 section 4.1 and section 4.4:** RFC 1034 section 4.3.2 step 3a
  copies every RR matching `QTYPE`. RFC 8482 section 4.1 explicitly allows a
  responder to answer `QTYPE = ANY` with a subset of at least one RRset
  (matching BIND's `minimal-any`), and RFC 8482 section 4.4 allows responders
  to behave differently over TCP by returning the full set.
- **Kind:** Chooses (RFC 8482 updates `QTYPE = ANY` handling to permit minimal
  responses; the spec parameterizes `ZoneAnswerComplete` and
  `ZoneWildcardRules` with `minimalAny`, enabled only over UDP when
  `Responder.minimalAnyOnUdp = true`).
- **Why:** prevents UDP amplification from small spoofed `ANY` queries while
  preserving full `ANY` answers over TCP.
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
