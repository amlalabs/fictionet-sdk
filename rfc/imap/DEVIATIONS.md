# Scope of the IMAP rules

These are separate predicates on octets, a command or a change to mailbox
state. They do not constitute a complete IMAP grammar or a trace of a
particular implementation.

## Mandatory requirements left out

* RFC 9051 and RFC 3501 sections 2 to 5, 7 and 9. The remaining ABNF,
  strict spacing and case rules, extension precedence, full rev1
  compatibility, modified UTF-7 preservation and Net-Unicode conversion
  need a complete grammar and character model. The rules describe
  counted data, tags, numbers and selected state changes. They omit
  displaying alerts, ignoring unknown fields, remembering all unsolicited
  changes, and client handling of incomplete, ambiguous or delayed data.
  Those require a user interface or a trace of both endpoints.
* Sections 5 to 7 and the compatibility appendices. Full history of
  immutable message attributes, flag permissions, keyword creation,
  UID allocation across concurrent sessions and special handling of
  INBOX on rename need a persistent hierarchy. The rules leave out
  subscription preservation, OLDNAME, automatic subscription notices,
  canonical reference resolution, precise wildcard and descendant
  matching, remote, subscribed and children attributes, stronger
  attribute implications, namespace privacy and races during listing.
  These depend on the namespace, access rules and other sessions.
* Sections 6 and 7. Complete STATUS accounting, MIME decoding and
  matching, search collation, partial octet handling, Seen side effects,
  address and body defaults, extension order, message transfer encoding,
  flag conflict resolution and authorization of APPENDUID need the
  message, search and store specifications. The rules cover selected
  outputs, atomicity and identity changes. They leave out ordering of
  unsolicited FETCH changes across multiple commands.
* Sections 6, 7, 9 and 11, RFC 2595 sections 2, 3, 6 and 9, RFC 4959
  sections 3 and 6. Complete capability negotiation, implicit TLS,
  certificate identity, cipher and minimum TLS version, confidentiality
  checks, weak password policy, mechanism support, base64 validation,
  mechanism-specific line limits and negotiated security layers need
  transport, account or authentication specifications. ACAP is outside
  IMAP.
* RFC 2177 section 3 and RFC 5161 section 3. Polling and accepting
  asynchronous updates when IDLE is unavailable need a client scheduler.
  CAPABILITY invariance after ENABLE needs the full capability history.
  RFC 7888 section 3 requires scanning every physical line including
  lines in invalid commands. The rule covers the octets bound by one
  such count, without a recovery automaton.
* RFC 2342 sections 5 and 6, RFC 6154 sections 4 and 6, RFC 2971
  sections 3 and 5. Multiple namespace groups, encoded prefixes, private
  extension naming, ignoring unknown attributes, METADATA entry
  validation, the full ID response, contact restrictions and rewriting
  ID at intermediaries rely on extension, metadata or deployment facts.
* RFC 4315 section 3 and RFC 6851 sections 3 and 4. Mapping actual
  source messages to destination UIDs, access rights and visibility
  across both mailboxes require a two-mailbox history.
* RFC 7162 sections 3, 6 and 7. Allocation and ordering across clients,
  entry-specific conflicts, conditional search and sort, history
  truncation, checking
  sequence matches against actual messages, live VANISHED membership,
  and complete cache invalidation need a concurrent history. The rules
  describe ordering, counts, selected conflicts and high water marks.
* RFC 6855 sections 3 to 7. Rejecting malformed UTF-8, normalizing
  names, UTF8=ONLY and invalidating caches on mode changes require
  character, deployment and cache models.

## Implementation boundaries

The [engine contract](../../crates/engines/imap/README.md) separates
protocol state from the mailbox program. Store answers must uphold the
advertised semantics. The engine checks response shape and selected
invariants. It cannot independently validate rights, search results,
UID assignments, flag changes or replay history.

The client serializes commands. The server answers ID with NIL. Neither
side implements a SASL security layer. Only the configured transport
provides TLS. The shared SCRAM mechanism accepts ASCII. Explicitly
allowing cleartext authentication overrides the default protection.

The codec recognizes the base operations and the named extensions.
It does not implement every ABNF production. HEADER.FIELDS currently
accepts atom field names, including their quoted spelling. APPEND
dates are checked for wire syntax. Several nested response values
remain strings or lists. MIME projection uses children exposed
by the shared parser. Transfer-encoded encapsulated messages need
separate bounded decoding and reparsing. A framing limit closes the
session instead of trying to find a new command boundary. The tests
use selected RFC examples and do not exhaust the published transcripts.
