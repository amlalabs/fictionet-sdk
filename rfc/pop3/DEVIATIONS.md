# Scope of the POP3 rules

The predicates cover one transaction, message numbering, deletion,
framing and selected capability and authentication obligations.

## Mandatory requirements left out

* RFC 1939 sections 3 to 7. Complete argument and reply grammar,
  USER/PASS order, lock exclusivity across simultaneous sessions, full
  UIDL uniqueness and non-reuse histories require a dialogue and
  persistent maildrop model. The timestamp freshness requirement for
  optional APOP would need a source of unique challenges.
* RFC 2449 sections 5 to 9. Parameter changes after authentication,
  LOGIN-DELAY upper bounds, EXPIRE reporting, and registration of
  capabilities and response codes need server policy or registry facts.
  The pipeline predicate describes ordered completion and window size,
  leaving buffer scheduling outside the rules.
* RFC 2595 sections 2, 5, 6 and 9 and RFC 5034 sections 3 to 5.
  Certificate identity, ciphers, negotiated protection strength,
  PLAIN availability and field lengths, authorization preparation,
  full base64 and mechanism grammar, maximum mechanism lengths and
  ordering and cache resets for SASL security layers require transport,
  account or SASL specifications. ACAP is a different protocol.

## Implementation boundaries

The [engine contract](../../crates/engines/pop3/README.md) assigns
persistent UIDLs, exclusive locking and actual removal to the maildrop
program. The client serializes commands. Multiline replies retain their
unstuffed bytes. The program interprets listing rows and response codes.

The server omits APOP, PIPELINING, EXPIRE, LOGIN-DELAY, IMPLEMENTATION
and RESP-CODES. The shared mechanisms do not negotiate SASL security
layers. SCRAM accepts ASCII. Only the adapter supplies TLS. Explicitly
allowing cleartext authentication overrides the default protection.
The tests exercise selected RFC examples and loopback programs. They
do not cover every published transcript.
