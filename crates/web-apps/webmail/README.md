# Postbox

A simulated mail host owns one `Webmail`. The HTTP site, SMTP delivery,
IMAP and POP3 borrow the same value. There is no network, system clock or
random draw inside the site. Use test accounts only. This simulation stores
passwords as plain text.

## Running a host

Create a site with `Webmail::default()` and call `add_account` with an ASCII
mailbox address and password. Addresses compare without ASCII case. Keep a
separate site for each host. Keep the connection engines and their pending
commands in the program. Copy all of them with the site to branch a world.

* For the website, serve `mail.test` with `Server<Webmail>` and use
  `/login`. Provide a fresh visit time and 32 random bytes on each answer.
  A session lasts a day. The two halves of the login input supply the
  session and form tokens. The website reads its own cookie and ignores
  any simulated user override. Run cleartext examples locally only.
* For incoming SMTP, pass each server event to `Webmail::smtp`. Submit its
  answer to that connection, keeping it for retry on a busy port. A final
  acceptance follows local storage. The envelope recipients decide who gets
  the mail. The host accepts no external envelope recipients. Each matching
  filter can queue one copy for forwarding. The first matching rule wins.
  The forwarded copy has a marker so two of these hosts cannot loop.
* `send` saves the sent copy and queues an envelope. `give_mail` transfers
  ownership to the program. Retain the transaction until the SMTP client
  reports its outcome. The host program must handle routing, retries, trace
  fields, delivery reports and the uncertain outcome after a lost reply.
* For IMAP and POP3 use a separate `imap::Session` or `pop3::Session` for
  each server engine. Pass application events to `answer` and submit the
  returned commands in order. Keep unsent commands across busy turns.
  Closing POP3 without an update discards deletion marks. If abandoning a
  connection or a refused snapshot, call `release` to unlock the maildrop.

Each account assigns stable numbers. A fresh delivery cannot reuse a number
removed by POP3. Trash remains readable. Even after a committed deletion,
a previously cloned Letter or an open reader keeps the original octets.
Sent mail, queued mail and copies of the site share immutable message bytes.
An SMTP command needs its own byte vector when it leaves the site.

## Scope

The browser shows Inbox, Sent, Archive, Spam and Trash. It searches sender
and subject using ASCII case folding. Conversations use the first References
identifier, with In-Reply-To as a fallback. It displays escaped plain text,
offers binary downloads and lets a user reply, move mail or file and forward
future deliveries. Spam is a folder with explicit user rules. There is no
automatic classifier. The website has one recipient and one optional file
per submission. The site stages a form privately, up to 2 MiB for compose
and 64 KiB for other actions. The HTTP server has no body collector.
Rendered pages and decoded attachments may take space proportional to their
contents. The host supplies long-term storage limits.

The IMAP adapter serves a read-only INBOX snapshot with SELECT, EXAMINE,
whole-message FETCH and UID FETCH, flags and sizes. Reselect for new mail.
Other folders, live updates, persistent modification history and IMAP
editing are outside this adapter. POP3 numbers refer to a locked snapshot.
The adapters check simulated passwords and decline SCRAM lookup. Transport
security and the choice of allowed authentication methods belong to the
program. The SMTP adapter handles ordinary local SMTP delivery.

## Checks

The [combined run](tests/site/browser.rs) delivers by SMTP, fetches the
same bytes by IMAP, logs in over HTTP on Fictionet TCP, reads the message,
posts a reply, then transfers the reply back by SMTP and reads it by IMAP.
Mail engines exchange byte-stream records directly in the test. No operating
system mail program or graphical browser is used. Other checks fork an
upload and selected reader sessions and test retrieval, cancellation,
forwarding and deletion. Follow the [isolation instructions](../common/README.md)
for any external client.

The browser tests in Cargo use the Fictionet client in memory and need
no host network. For a real browser, start the host and browser together
in a [private loopback network](../common/README.md). Never use a public
mail service for the tests.
