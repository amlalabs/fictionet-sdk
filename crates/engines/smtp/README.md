# SMTP, submission and local delivery

The SMTP engine, including submission and LMTP, has no Lean proof yet. Its rules in [`rfc/smtp/`](../../../rfc/smtp/) are written from the RFCs; no proof uses them yet, and they have not been reviewed.

Call `Smtp::new(now, role, config)` for each connection. The caller supplies
a monotone `Time` in microseconds. Cloning copies the complete
state, including any pending question, unconsumed input and unsent bytes.
Keep clones containing account data private.

## Drive the ports

As in IMAP and POP3, `Read` and `Write` are the byte stream’s event and
command types. The caller drives the stream and chooses the server policy.

1. Drain `give_below` into the byte stream in order. Each write owns a
   bounded segment. Finish sending that segment before taking another.
2. Drain `give_above`. A server receives one question at a time. Use
   `take_above` to answer after making room. A refused command is returned
   to you. A busy refusal leaves the clock and pending work alone. Try
   the same command again after draining. At or after the deadline an
   available port returns `Sequence` and reports `Closed(Timeout)`.
3. Call `step` after making room. A wake at zero means work is ready now.
   Otherwise wait for input, an application answer or the absolute deadline.
   While `room_below` holds, supply at most one stream event per call to
   `take_below`. Split large reads at the segment limit.

For example, a server can receive MAIL and multiple RCPT commands in one
segment. It first gives the program `Sender`. Answer with `Decide`. Pull the
reply and step again. Answer each `Recipient` the same way. The `Message`
question contains the original reverse path, only accepted recipients and
the complete unstuffed message. On LMTP, `Deliver` takes one decision per
accepted recipient in arrival order. A single `Decide` applies to all.

Check whether a recipient is local or relaying is authorized before
accepting it. Store or queue mail before the final acceptance. The site
provides the trace and return path using its transport metadata. Do not
trust a MAIL AUTH value, header sender or peer greeting as proof of identity.

A client greets automatically. After `Ready`, use `StartTls` if required.
At `StartTls` on either end flush earlier writes, discard any plaintext in
the adapter and start TLS. Verify the peer according to the service policy.
On failure discard the connection. On success supply `TlsEstablished` and
only decrypted bytes. The client greets again. No credentials are offered
on plaintext unless `Authentication::AllowPlaintext` was chosen explicitly.

For PLAIN and LOGIN the site answers `Verify` with `Verified`. Check both
the password and requested identity. For SCRAM answer `Lookup` with
`Account`. Supply a fresh unpredictable printable nonce suffix without
commas. Provide a different fresh nonce on the client. Account salts must
also be supplied by the caller. The server uses a stored verifier.

Use `Send` with CRLF-terminated data. A client pipelines MAIL and RCPT
when advertised. It waits for the accepted recipients before DATA or
BDAT. `Results` includes an outcome for every recipient, including
duplicates. A lost final reply leaves delivery uncertain. A negative
chunk reply can leave a reset outstanding after the results are known.

## Limits and storage

| Bound | Default |
| --- | --- |
| Stream segment | 16 KiB |
| Command with extensions | 1536 octets including CRLF |
| Ordinary command and reply line | 512 octets including CRLF |
| Multiline reply | 16 KiB |
| Decoded SASL message | 8192 octets |
| SCRAM work factor | 4096 through 1,000,000 |
| Recipients | 100 |
| Message | 25 MiB |
| Aggregate MIME headers | 256 KiB |
| MIME entities including the root | 1024 |
| MIME depth below the root | 24, capped at 64 |
| Message line | 998 octets before CRLF and dot stuffing |
| Timeout | 600 seconds |

These are individual limits. Allow space for one message, the current
stream segment, a line, a reply per recipient, the envelope and queued
output. The client may hold the original and a transparency-encoded copy
during DATA. Both endpoints inspect nested MIME headers for SMTPUTF8.
They inspect the headers present on the wire, leaving transfer-encoded
message/global data for the mail reader. Parsing stored MIME has its own
limits in the message crate.
Set smaller values for constrained services with care. They may fall
below Internet SMTP minima.

## Delivery

Use `fictionet_proto_smtp::exchangers` with successful MX answers. Supply a
fresh random rank per record and flag every name or address of this relay.
Resolve each chosen host and try addresses in resolver order. Keep resolver
errors separate from a successful empty result. Retry temporary failures
with `Retry::next` in seconds. Its default doubles from 30 minutes to four
hours and expires after five days.

`Message::notification` builds a delivery report from one optional
attempt per original recipient. Use the returned envelope, including its
null sender. The function honors NOTIFY, RET, ORCPT and ENVID. It can return
no message. For an ASCII return address it encodes international parts in
base64. A non-ASCII return address needs SMTPUTF8. The queue owns the
decision to send a delayed report.

See [session examples](tests/session.rs), [delivery reports](tests/dsn.rs)
and the [scope of the rules](../../../rfc/smtp/DEVIATIONS.md).
