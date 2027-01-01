/-! # Command and reply obligations -/
namespace Smtp

/- RFC 5321 §2.3.8, verbatim:
   Conforming implementations MUST
   NOT recognize or generate any other character or character sequence
   as a line terminator.
-/
/-- Only CR followed by LF terminates a line. Interior octets exclude both. -/
def LineWire (body wire : List UInt8) : Prop :=
  13 ∉ body ∧ 10 ∉ body ∧ wire = body ++ [13,10]

/- RFC 5321 §2.4, verbatim:
   The
   local-part of a mailbox MUST BE treated as case sensitive.
-/
/-- Transport does not change local-part case. -/
def LocalPart (received forwarded : String) : Prop := received = forwarded

/- RFC 5321 §4.1.1.5, verbatim:
   Any stored sender, recipients, and mail data MUST be
   discarded, and all buffers and state tables cleared.
-/
/-- RSET discards the envelope and content but keeps the session open. -/
def Reset (sender : Option String) (rcpts : List String) (data : List UInt8)
    (reply : Nat) (closed : Bool) : Prop :=
  sender = none ∧ rcpts = [] ∧ data = [] ∧ reply = 250 ∧ closed = false

/- RFC 5321 §4.1.1.10, verbatim:
   the receiver MUST send a "221 OK" reply,
   and then close the transmission channel.
-/
/-- The goodbye precedes the close. -/
def Quit (reply replyTime closeTime : Nat) : Prop := reply = 221 ∧ replyTime < closeTime

/- RFC 5321 §4.1.4, verbatim:
   If the transaction beginning command argument is not acceptable, a
   501 failure reply MUST be returned and the SMTP server MUST stay in
   the same state.
-/
/-- A syntax or sequence failure does not move the transaction along. -/
def Refused {α : Type} (before after : α) (badArgument : Bool) (reply : Nat) : Prop :=
  after = before ∧ reply = (if badArgument then 501 else 503)

/- RFC 5321 §4.2.1, verbatim:
   In a multiline reply, the reply code on each of the lines MUST be the
   same.
-/
/-- Hyphens continue a reply. The last line does not continue it. -/
def Multi (code : Nat) (lines : List (Nat × Bool)) : Prop :=
  ∃ n, lines = List.replicate n (code,true) ++ [(code,false)]

/- RFC 5321 §4.2, verbatim:
   textstring     = 1*(%d09 / %d32-126) ; HT, SP, Printable US-ASCII
-/
/-- SMTP reply text may contain horizontal tabs. Bare codes need no text. -/
def ReplyText (text : List UInt8) : Prop :=
  text ≠ [] ∧ ∀ c ∈ text, c = 9 ∨ (32 ≤ c ∧ c ≤ 126)

/- RFC 6531 §3.7.4.2, verbatim:
   server MUST NOT use UTF-8 strings in replies if the SMTP client does
   not specifically allow such replies by transmitting this parameter
   with the VRFY and EXPN commands.
-/
/-- Permission for international verification replies is specific to that command. -/
def Verification (permission internationalReply : Prop) : Prop :=
  internationalReply → permission

/- RFC 5321 §4.5.1, verbatim:
   The following commands MUST be
   supported to conform to this specification:
-/
/-- Base SMTP verbs, including the fallback greeting. -/
def Minimum (commands : List String) : Prop :=
  ∀ c ∈ ["EHLO","HELO","MAIL","RCPT","DATA","RSET","NOOP","QUIT","VRFY"], c ∈ commands

/- RFC 5321 §4.5.1, verbatim:
   the special case of "RCPT TO:<Postmaster>"
   (with no domain specification), MUST be supported.
-/
/-- The postmaster role does not require a domain. -/
def Postmaster (supports : String → Prop) : Prop :=
  ∀ s : String, s.toLower = "postmaster" → supports s

/- RFC 5321 §4.5.3.1.10, verbatim:
   it MUST use a response code of
   452
-/
/-- An exhausted recipient buffer is a transient failure. -/
def Exhausted (reply : Nat) : Prop := reply = 452

/- RFC 5321 §5.1, verbatim:
   If a
   temporary error is returned, the message MUST be queued and retried
   later
-/
/-- Temporary DNS errors defer delivery. NXDOMAIN and unusable MX sets are errors. -/
def Lookup (temporary nonexistent unusable queued retry error : Prop) : Prop :=
  (temporary → queued ∧ retry) ∧ (nonexistent ∨ unusable → error)

/- RFC 2920 §3.1, verbatim:
   The EHLO, DATA, VRFY, EXPN, TURN,
   QUIT, and NOOP commands can only appear as the last command in a
   group
-/
/-- These verbs end a pipeline group. No reply in the group is skipped. -/
def Group (commands : List String) (checked : Nat) : Prop :=
  checked = commands.length ∧ ∀ c ∈ commands.dropLast,
    c ∉ ["EHLO","DATA","VRFY","EXPN","TURN","QUIT","NOOP"]

/- RFC 3207 §4, verbatim:
   After receiving a 220 response to a STARTTLS command, the client MUST
   start the TLS negotiation before giving any other SMTP commands.
-/
/-- No command can cross the interval between acceptance and TLS. -/
def Barrier (accepted handshake nextCommand : Nat) : Prop :=
  accepted < handshake ∧ handshake < nextCommand

/- RFC 4954 §4, verbatim:
   If the server receives such a response, it MUST reject the
   AUTH command by sending a 501 reply.
-/
/-- A lone asterisk in place of a SASL response cancels authentication. -/
def Cancel (response : String) (reply : Nat) (authenticated : Bool) : Prop :=
  response = "*" → reply = 501 ∧ authenticated = false

/- RFC 4954 §8, verbatim:
                        ;; The decoded form of the xtext MUST be
                        ;; either a <mailbox> or the two
                        ;; characters "<>"
-/
/-- A submitter is a mailbox or an explicit indication that the identity is unknown. -/
def Submitter (mailbox : String → Prop) (decoded : String) : Prop :=
  mailbox decoded ∨ decoded = "<>"

/- RFC 4954 §5, verbatim:
        If the server does not sufficiently trust the authenticated
        identity of the client, or if the client is not authenticated,
        then the server MUST behave as if the AUTH=<> parameter was
        supplied.
-/
/-- Only an authenticated, trusted client may assert the original identity. -/
def AssertIdentity (authenticated trusted : Prop) (effective : String) : Prop :=
  (¬authenticated ∨ ¬trusted) → effective = "<>"

/- RFC 3030 §2, verbatim:
   The resulting state from a failed BDAT command is indeterminate.  A
   RSET command MUST be issued to clear the transaction before
   additional commands may be sent.
-/
/-- Before sending anything else after a failed chunk, reset the transaction. -/
def AfterChunkFailure (more : List String) : Prop :=
  more = [] ∨ more.head? = some "RSET"

/- RFC 2033 §4.1, verbatim:
   The HELO and EHLO commands of ESMTP are replaced by the LHLO command.
-/
/-- A local delivery server accepts LHLO and cannot accept an SMTP greeting. -/
def LocalGreeting (verb : String) (reply : Nat) : Prop :=
  verb ∈ ["LHLO","HELO","EHLO"] ∧ (reply / 100 = 2 → verb = "LHLO")

/- RFC 2033 §4.2, verbatim:
   RCPT commands in the mail transaction, the DATA command MUST fail
   with a 503 reply code.
-/
/-- LMTP needs at least one accepted recipient before DATA. -/
def LocalData (accepted reply : Nat) : Prop := accepted = 0 → reply = 503

/- RFC 2033 §4.3, verbatim:
   If there were no
   previously successful RCPT commands in the mail transaction, then the
   BDAT LAST command returns zero replies.
-/
/-- Only the last chunk returns a reply for every successful recipient. -/
def LocalChunk (last : Bool) (accepted replies : Nat) : Prop :=
  replies = if last then accepted else 1

/- RFC 2033 §5, verbatim:
   the client MUST process the replies that
   arrived and treat the rest as temporary failures.
-/
/-- A disconnect after some final replies cannot undo those deliveries. -/
def LocalDisconnect (replies results : List Nat) (count : Nat) : Prop :=
  ∃ missing, results = replies ++ missing ∧ results.length = count ∧
    ∀ code ∈ missing, code / 100 = 4

end Smtp
