# POP3

The POP3 engine has no Lean proof yet. Its rules in [`rfc/pop3/`](../../../rfc/pop3/) are written from the RFCs; no proof uses them yet, and they have not been reviewed.

`fictionet-engine-pop3` provides one client or server. It re-exports
`fictionet-proto-pop3` as `proto` and the shared authentication crate as
`sasl`. The server retains message numbers, UIDLs, sizes and deletion
marks. It asks for message octets on demand.

## Ports

Construct `Pop3::new(now, role, config)`. Supply `fictionet_core::Time`
in microseconds. A server queues its greeting immediately. Drain
`give_below()` in order, writing each `Write::Write { span }` before
`Write::Close`. Drain `give_above()` for program events. When
`room_below()` allows it, submit `Read::Data { span: Octets::new(bytes) }`
to `take_below(now, event)`. Keep any event returned on a busy port.
Split large inputs first.

Check `room_above()` before `take_above(now, command)`. The command
must also be legal in the current state. A refusal returns the error and
the whole command. On `Err((Error::Busy, command))` drain the ports, then
retry with `*command`. The busy call leaves the clock alone.

Call `step(now)` after draining the ports. `wake()` gives zero for buffered
work, an absolute deadline for inactivity, or `None` when blocked or without
a deadline. Clone the session and its corresponding application snapshot
together.

## Client

Wait for the initial `Event::Reply`. Submit one `Command::Send` at a time.
A reply contains `proto::Status` and, for successful multiline commands,
the complete unstuffed block with CRLF preserved and the final dot removed.
`capabilities()` records the last successful CAPA. USER and PASS are
separate commands. Issue PASS immediately after a successful USER.

For AUTH supply decoded bytes. Use `sasl::Client` with a caller-supplied
fresh nonce for SCRAM. CAPA must advertise the mechanism before an initial
response. If that response would exceed the command limit the engine sends
it after the empty challenge. Feed other `Status::Challenge` values to
`respond` and return `Command::Respond(Some(bytes))`. Cancel with `None`.
Check the final positive reply and `complete()` before relying on success.

## Transport and maildrop

By default STLS is available and all authentication requires TLS. Only
`allow_cleartext` overrides that rule. Set `secure` for an already protected
connection. On `Event::StartTls` finish writing plaintext, discard any
plaintext buffered by the adapter and install verified TLS. Report the
outcome with `Command::Tls`. Failure closes the connection. Issue CAPA
again. Keep raw frames, requests and credentials out of logs.

* `Event::Verify` asks for account, password and authorization checks.
  On `Event::Lookup` authorize the identity and supply a SCRAM verifier
  and fresh nonce suffix through `Command::Verifier`. Wait for
  `Event::Authenticated` after SCRAM. Reject failures with `Command::Reject`.
* Acquire an exclusive maildrop lock before `Command::Open(entries)`.
  The first entry is message one. Keep the order fixed until closure.
  UIDLs are persistent printable identifiers of 1 to 70 octets. Sizes
  count the original CRLF message before stuffing. If opening fails,
  release any lock before rejecting the request.
* `Event::Retrieve(number, top)` asks for the complete message, also for
  TOP. Return `Command::Message(bytes)` or `Reject`. An invalid size or
  wire format returns an error and leaves the request pending. TOP keeps
  all headers, the blank separator and up to the requested body lines.
  The engine handles dot transparency and checks every line.
* DELE only marks. RSET clears all marks. Commit only on `Event::Update`
  after QUIT in transaction. Remove the listed numbers from the locked
  snapshot, release the lock and report `Command::Updated(success)`.
  `Event::Closed` releases any remaining lock. A timeout or disconnect
  without an update discards all marks.

## Defaults

| Config field | Default |
|---|---|
| `segment` | 64 KiB |
| `messages` | 100,000 entries |
| `limits.command` | 255 octets including CRLF |
| `limits.status` | 512 octets including CRLF |
| `limits.sasl` | 16 KiB per continuation line |
| `limits.line` | 1000 octets before dot stuffing, including CRLF |
| `limits.headers` | 256 KiB including the separator |
| `limits.message` | 16 MiB per message or multiline block before stuffing |
| `sasl.bytes` / `sasl.iterations` | 8192 / 1,000,000 |
| `timeout` | 10 minutes, also the server minimum when enabled |

Encoding and cloning can allocate additional copies. A bare CR or LF
terminates input. The server validates the complete message before sending
a positive status. Sizes follow the CRLF counting used with
[Dovecot's default size policy](https://doc.dovecot.org/main/core/summaries/settings.html#pop3-fast-size-lookups).
The program decides whether POP3 reads affect IMAP flags. There is no
implicit flag update. See the [scope notes](../../../rfc/pop3/DEVIATIONS.md)
and [public dialogues](tests/session.rs).
