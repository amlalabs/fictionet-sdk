# IMAP

The IMAP engine has no Lean proof yet. Its rules in [`rfc/imap/`](../../../rfc/imap/) are written from the RFCs; no proof uses them yet, and they have not been reviewed.

`fictionet-engine-imap` owns one connection. It re-exports the wire crate
as `proto`, the message reader as `message` and the authentication crate as
`sasl`. All three work with allocated values and no I/O. Clone the engine,
the program's pending work and the mailbox view together to fork a session.

## Driving a connection

1. Construct `Imap::new(now, role, config)`. Time is `fictionet_core::Time`
   in microseconds. A server starts with a greeting to write.
2. Drain `give_below()` in order. Send each `Write::Write { span }` before
   a final `Write::Close`. Drain `give_above()` for application events.
3. When `room_below()` is true, pass `Read::Data { span }` with
   `Octets::new(bytes)` to `take_below(now, event)`. A busy port returns
   the event. Retain it. Split long input into segments first.
4. When `room_above()` is true, `take_above(now, command)` accepts a
   command legal in the current state. A refusal returns the error and
   the whole command. On `Err((Error::Busy, command))` drain the ports,
   then retry with `*command`. The busy call leaves the clock alone.
   An unfinished store request still needs an answer.
5. Call `step(now)` after draining. Repeat while work remains. `wake()`
   returns `Some(Time(0))` for buffered input, an absolute deadline for
   inactivity or `None` while blocked or without a deadline.

The server processes pipelined commands in order. A client sends one
`Command::Send(proto::Request { tag, command })` at a time. It receives
each `Event::Reply`, including untagged updates. Wait for `Response::Done`
with the matching tag. The engine manages literal continuations and tags.
After `Event::Idle` a client can submit `Command::Done`. A server can push
`Command::Data` and `Command::Notice` until the client ends IDLE. The
server answers DONE itself. Drain updates promptly so DONE can be read.

## Protection and authentication

Set `secure` only for an already protected stream. Otherwise offer
STARTTLS by default. On `Event::StartTls` drain the last plaintext write,
discard any plaintext still queued by the adapter, negotiate and verify
TLS outside the engine, then submit `Command::Tls(success)`. No more
plaintext enters the engine. Failure closes it. Request CAPABILITY again
over the protected connection.

Both roles gate LOGIN and every SASL mechanism on protection. Only
`allow_cleartext` overrides that policy. The default for passwords follows
[Dovecot's auth_allow_cleartext setting](https://doc.dovecot.org/main/core/summaries/settings.html#auth-allow-cleartext).
Do not log raw requests, challenges, frames or stream buffers.

* On `Event::Verify` check the account, password and authorization identity.
  Reply with `Command::Finish` and an OK or NO status.
* On `Event::Lookup` authorize the requested identity. Return
  `Command::Verifier` with a SCRAM verifier and a fresh caller-supplied
  nonce suffix, or finish with NO. After `Event::Authenticated` open the
  account and finish with OK or NO. Apply account policy and throttling
  outside the engine.
* On the client, create a `sasl::Client` with a fresh client nonce for
  SCRAM. An optional initial response comes from `respond(&[])`. Without
  SASL-IR the engine defers it until the empty challenge. Pass decoded
  `Event::Challenge` bytes to `respond` and submit `Command::Respond`.
  Use `None` to cancel. Require both a tagged OK and `complete()`.

## The mailbox program

The greeting offers both revisions. The connection starts in rev1 mode.
Use ENABLE IMAP4rev2 before the first selection for rev2. A client also
recognizes a rev2-only greeting. Check `enabled()` for UTF8=ACCEPT,
CONDSTORE and QRESYNC. Names use their wire spelling. The program maps
rev1 modified UTF-7 with `proto::decode_mailbox` and `encode_mailbox`.
Handle INBOX without regard to ASCII case. Validate and normalize
Net-Unicode names at the store boundary.

Each `Event::Request` contains a parsed `proto::Command`. Supply zero or
more `Data` or `Notice` commands, draining each write, then one `Finish`.
The engine retains selection facts and command context. The application
owns mail, rights, durable identities, history and the following work.

* For SELECT and EXAMINE send FLAGS and EXISTS. Send RECENT for rev1,
  plus UNSEEN where applicable. For rev2 send LIST with the current name
  and attributes. Send OK notices with UIDVALIDITY, UIDNEXT and
  PERMANENTFLAGS. With CONDSTORE include HIGHESTMODSEQ or NOMODSEQ.
  Finish with READ-ONLY for a read-only selection. EXAMINE implies it.
  On reselection the old selection is gone even if the new one fails.
* For LIST apply the reference, patterns, subscriptions, selection and
  return options. Include special uses and requested STATUS information.
  Supply NAMESPACE with three groups of prefixes. Enforce visibility,
  hierarchy and special-use policy when creating or changing names.
* For SEARCH evaluate the typed keys against the snapshot. Decode MIME
  and header words before comparisons. Reject unsupported charsets with
  NO and BADCHARSET. Send one `Data::Search` with ascending unique matches,
  even for no matches or only SAVE. Use UIDs for UID SEARCH. Supply the
  relevant highest modification sequence for nonempty MODSEQ results.
  The server formats SEARCH or ESEARCH and honors RETURN. Maintain the
  saved identities for `$` according to RFC 9051 section 6.4.4.1.
* For FETCH use `proto::message::{envelope, structure, section}` with
  `message::Message::parse`. Supply each `Data::Fetch` with the current
  sequence number and wire item names. Drop PEEK from reply names, and
  use only the origin on partial replies. Return NO with UNKNOWN-CTE for
  unsupported BINARY decoding. Apply Seen changes only when appropriate.
  Send UID for UID commands and updates. With persistent CONDSTORE supply
  UID and MODSEQ on all FETCH answers, including ordinary reads.
* For conditional STORE compare the affected entries, update successful
  ones and report conflicts with MODIFIED. Issue fresh modification
  sequences. Report HIGHESTMODSEQ when the first enabling command runs
  against an open mailbox. Keep expunge history. For QRESYNC check
  UIDVALIDITY and match data, report VANISHED (EARLIER) before changed
  messages, and use ordinary VANISHED for live removals. Finish a
  successful QRESYNC expunge or move that removed messages with
  HIGHESTMODSEQ. CLOSE expunges silently when writable. UNSELECT does not.
* APPEND and COPY require atomic store operations. Preserve at least one
  copy per message on MOVE failure. Report APPENDUID and COPYUID when
  permitted, using an untagged OK for MOVE mappings before removals.
  Report TRYCREATE where appropriate. A selected NOOP asks for pending
  changes. On closure discard session state and any uncommitted work.

## Bounds and interoperability

| Config field | Default |
|---|---|
| `segment` | 64 KiB |
| `limits.line` | 64 KiB including CRLF, excluding counted data |
| `limits.literal` / `limits.frame` | 16 MiB / 17 MiB |
| `limits.tokens` / `limits.depth` | 4096 / 16, depth capped at 32 |
| `message.bytes` / `message.headers` | 25 MiB / 256 KiB across the tree |
| `message.line` | 8192 header octets before CRLF |
| `message.parts` / `message.depth` | 1024 / 24, depth capped at 64 |
| `sasl.bytes` / `sasl.iterations` | 8192 / 1,000,000 |
| `timeout` | 30 minutes, also the server minimum when enabled |
| `literals` | LITERAL+ |

These limits bound individual inputs. Decoding, formatting and cloning
can each allocate another copy. Keep application results within the
same bounds. Bare CR or LF outside a literal ends the session. Counted
octets stay in that literal. A framing overflow closes the connection.
The server accepts synchronizing literals in all three modes. LITERAL-
permits a plus through 4096 octets. Rev2 includes this behavior.

The client accepts incomplete selection facts from older servers, as
observed with Twisted. Missing facts remain optional. The server checks
the required set before a successful selection. See the
[scope notes](../../../rfc/imap/DEVIATIONS.md) and
[public dialogues](tests/session.rs).
