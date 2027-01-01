/-! # Obligations across IMAP commands

Times below are positions in the conversation. Earlier positions
precede later ones regardless of how the octets were segmented.
-/
namespace Imap

/- RFC 9051 §2.2.2, verbatim:
   failure of the operation.  It is tagged with the same tag as the
   client command that began the operation.
-/
/-- Match tags exactly even though command keywords ignore case. -/
def Completion (request reply result : String) : Prop :=
  request = reply ∧ result ∈ ["OK", "NO", "BAD"]

/- RFC 9051 §5.3, verbatim:
   size of the data does not exceed the underlying transport's available
   window size or (2) use non-blocking writes.
-/
/-- Outside a command the server can push data if it avoids deadlock.
EXPUNGE is excluded even when the window has room. -/
def OutsideCommand (kind : String) (size window : Nat) (nonblocking : Bool) : Prop :=
  kind ≠ "EXPUNGE" ∧ (size ≤ window ∨ nonblocking)

/- RFC 9051 §5.4, verbatim:
   least 30 minutes.  The receipt of any command from the client during
   that interval resets the autologout timer.
-/
/-- Authenticated inactivity is measured from the most recent command. -/
def Autologout (interval lastCommand logout : Nat) : Prop :=
  1800 ≤ interval ∧ lastCommand + interval ≤ logout

/- RFC 9051 §5.5, verbatim:
   and command continuations MUST be negotiated before any subsequent
   command is initiated.
-/
/-- The client cannot pipeline through a continuation or expose a
sequence number to an intervening expunge. -/
def Pipeline (prior : String) (usesSequence : Bool)
    (continuationsDone finish startNext : Nat) : Prop :=
  continuationsDone < startNext ∧
    (usesSequence → prior ∉ ["FETCH", "STORE", "SEARCH"] → finish < startNext)

/- RFC 9051 §5.5, verbatim:
   detects a possible ambiguity, it MUST execute commands to completion
   in the order given by the client.
-/
/-- Ambiguous operations on the server are serialized. -/
def Execution (ambiguous : Bool) (finish startNext : Nat) : Prop :=
  ambiguous → finish < startNext

/- RFC 9051 §6.1.1, verbatim:
   supports.  The server MUST send a single untagged CAPABILITY response
-/
/-- Count untagged CAPABILITY replies for a successful enquiry.
A dual-version server includes both version atoms. -/
def Capability (rev1 rev2 : Bool) (replies : List (List String)) : Prop :=
  ∃ names, replies = [names] ∧ (rev1 ∨ rev2) ∧
    (rev1 ↔ "IMAP4REV1" ∈ names) ∧ (rev2 ↔ "IMAP4REV2" ∈ names)

/- RFC 6855 §5, verbatim:
   use UTF-8 usernames or passwords, it MUST use the IMAP "AUTHENTICATE"
   command, which is already capable of passing UTF-8 usernames and
   credentials.
-/
/-- International credentials belong in SASL. LOGINDISABLED also
bars ordinary login for an ASCII username and password. -/
def LoginMethod (international disabled : Bool) (method : String) : Prop :=
  method = "AUTHENTICATE" ∨ (method = "LOGIN" ∧ ¬ international ∧ ¬ disabled)

/- RFC 4959 §3, verbatim:
   does not support an initial response, the server MUST reject the
   command with a tagged BAD response.
-/
/-- An initial response to a server-first mechanism is an error. -/
def InitialAllowed (clientFirst present : Bool) (result : String) : Prop :=
  present → ¬ clientFirst → result = "BAD"

/- RFC 9051 §6.3.2, verbatim:
   currently selected mailbox before attempting the new selection.
-/
/-- Even an unsuccessful attempt to open a mailbox leaves the previous
selection behind. -/
def Reselect (target : String) (ok : Bool) (after : Option String) : Prop :=
  after = (if ok then some target else none)

/- RFC 9051 §6.4.4, verbatim:
   Note that if CHARSET is not provided, IMAP4rev2 servers MUST assume
   UTF-8, so selecting CHARSET UTF-8 is redundant.
-/
/-- Support ASCII and UTF-8. An unknown charset is an operation failure. -/
def SearchCharset (explicit : Option String) (supported : String → Prop)
    (used result : String) : Prop :=
  supported "US-ASCII" ∧ supported "UTF-8" ∧
  used = explicit.getD "UTF-8" ∧ (¬ supported used → result = "NO")

/- RFC 9051 §6.4.4, verbatim:
      In absence of any other SEARCH result option, the SAVE result
      option also suppresses any ESEARCH response that would have been
      otherwise returned by the SEARCH command.
-/
/-- Count the replies to a successful search using the base options.
An empty option list requests ALL. Empty sets omit MIN, MAX and ALL.
COUNT is returned even for zero matches if requested. -/
def SearchReplies (options : List String) (matchesCount replies : Nat)
    (fields : List String) (count : Option Nat) : Prop :=
  let requested := if options.isEmpty then ["ALL"] else options
  replies = (if requested.all (· == "SAVE") then 0 else 1) ∧
  (∀ k ∈ ["MIN", "MAX", "ALL"], k ∈ fields ↔ k ∈ requested ∧ matchesCount > 0) ∧
  count = (if "COUNT" ∈ requested then some matchesCount else none)

/- RFC 9051 §6.4.5.1, verbatim:
   The MIME part specifier MUST be prefixed by one or more numeric part
   specifiers.
-/
/-- MIME headers belong to a part. Message text under a part number
requires an encapsulated message. -/
def Section (path : List Nat) (kind : String) (encapsulated : Bool) : Prop :=
  (∀ n ∈ path, 0 < n ∧ n < 2^32) ∧ (kind = "MIME" → path ≠ []) ∧
  (path ≠ [] → kind ∈ ["HEADER", "HEADER.FIELDS", "HEADER.FIELDS.NOT", "TEXT"] →
    encapsulated)

/- RFC 9051 §6.4.7, verbatim:
   implementations MUST restore the destination mailbox to its state
   before the COPY attempt (other than possibly incrementing UIDNEXT),
   i.e., partial copy MUST NOT be done.
-/
/-- Copy all requested messages or restore the previous contents. -/
def Copy (ok : Bool) (before copied after : List (List UInt8)) : Prop :=
  after = if ok then before ++ copied else before

/- RFC 9051 §6.4.7, verbatim:
   MUST send the response code "[TRYCREATE]" as the prefix of the text
   of the tagged NO response.
-/
/-- A missing destination cannot be created automatically. -/
def MissingDestination (impossible created : Bool) (result : String)
    (code : Option String) : Prop :=
  ¬ created ∧ result = "NO" ∧ (¬ impossible → code = some "TRYCREATE")

/- RFC 9051 §6.4.7, verbatim:
   MUST NOT send a COPYUID response code as it would disclose
   information about the mailbox.
-/
/-- For a successful copy disclose the UID mapping only with read access.
An unstable destination allows omission. -/
def CopyUid (readable unstable sent : Bool) (src dst : List Nat) : Prop :=
  (sent → readable ∧ src.length = dst.length) ∧ (readable ∧ ¬ unstable → sent)

/- RFC 9051 §7.5.2, verbatim:
      sending data in a BINARY[...] FETCH data item, servers MUST ensure
      that textual line-oriented sections are always transmitted using
      the IMAP CRLF line termination syntax, regardless of the
      underlying storage representation of the data on the server.
-/
/-- Each line break in a decoded text section is CRLF before slicing. -/
def BinaryText (breaks : List (List UInt8)) : Prop :=
  ∀ ending ∈ breaks, ending = [13, 10]

/- RFC 9051 §7.5.2, verbatim:
      value returned MUST match the size of the <nstring> or <literal8>
      that will be returned by the corresponding FETCH BINARY request.
-/
/-- Compare BINARY.SIZE with the decoded octets. If decoding is
unavailable, fail the request with the specified code. -/
def BinarySize (decoded : Option (List UInt8)) (size : Nat) (result code : String) : Prop :=
  match decoded with
  | some data => size = data.length
  | none => result = "NO" ∧ code = "UNKNOWN-CTE"

/- RFC 7162 §3.1.2.2, verbatim:
   A server that returned the NOMODSEQ response code for a mailbox MUST
   reject (with a tagged BAD response) any of the following commands
-/
/-- After NOMODSEQ reject a conditional fetch, a fetch or search for
MODSEQ, and a conditional store for this selection. -/
def NoModSeq (changedSince modSeq unchangedSince : Bool) (result : String) : Prop :=
  changedSince ∨ modSeq ∨ unchangedSince → result = "BAD"

/- RFC 7162 §3.1.3, verbatim:
   server MUST return in the tagged response a MODIFIED response code.
-/
/-- Conflicts refer to sequence numbers or UIDs according to the command. -/
def Modified (uid : Bool) (failed : List (Nat × Nat)) (reported : List Nat) : Prop :=
  ∀ i, i ∈ reported ↔ ∃ m ∈ failed, i = (if uid then m.2 else m.1)

/- RFC 7162 §3.2.5, verbatim:
   for the mailbox being opened, then the server MUST ignore the
   remaining parameters and behave as if no dynamic message data
   changed.
-/
/-- A validity mismatch or lack of persistence rules out replay. -/
def Replay (present requested : Nat) (persistent : Bool)
    (vanished changed : List Nat) : Prop :=
  present ≠ requested ∨ ¬ persistent → vanished = [] ∧ changed = []

/- RFC 7162 §3.2.7, verbatim:
   the server MUST send the updated per-mailbox modification sequence
   using the HIGHESTMODSEQ response code (see Section 3.1.2.1) in the
   tagged OK response.
-/
/-- On a successful quick resynchronizing expunge report the new
persistent high water mark when at least one message was removed. -/
def ExpungeResult (removed highest : Nat) (reported : Option Nat) : Prop :=
  0 < removed → reported = some highest

/- RFC 7162 §3.2.8, verbatim:
   The server MUST NOT send the updated per-mailbox modification
   sequence using the HIGHESTMODSEQ response code (see Section 3.1.2.1)
-/
/-- CLOSE removes silently, without advancing the client's cache. -/
def CloseResult (expunges vanished : List Nat) (reported : Option Nat) : Prop :=
  expunges = [] ∧ vanished = [] ∧ reported = none

/- RFC 7162 §3.2.11, verbatim:
   the extension defined in this document MUST return the CLOSED
   response code when the currently selected mailbox is closed
-/
/-- CLOSED separates old and new mailbox responses during reselection. -/
def Closed (oldReplies newReplies : List Nat) (boundary : Nat) : Prop :=
  (∀ i ∈ oldReplies, i < boundary) ∧ (∀ j ∈ newReplies, boundary < j)

/- RFC 4959 §3, verbatim:
   such a situation, clients MUST fall back to an IMAP [RFC3501]
   compatible mode.
-/
/-- Without SASL-IR a client waits for a challenge. -/
def AuthFallback (offered initial : Bool) (challenge reply : Nat) : Prop :=
  ¬ offered → ¬ initial ∧ challenge < reply

/- RFC 2595 §3.2, verbatim:
   An IMAP client which complies with this specification MUST NOT issue
   the LOGIN command if this capability is present.
-/
/-- The server supports LOGINDISABLED with STARTTLS. Its presence
rules out sending LOGIN. -/
def LoginDisabled (startTls supported advertised login : Bool) : Prop :=
  (startTls → supported) ∧ (advertised → ¬ login)

/- RFC 2595 §3.1, verbatim:
      The STARTTLS command is only valid in non-authenticated state.
      The server remains in non-authenticated state, even if client
      credentials are supplied during the TLS negotiation.
-/
/-- A TLS client certificate alone does not log in the user. -/
def TlsState (loggedInBefore loggedInAfter : Bool) : Prop :=
  ¬ loggedInBefore ∧ ¬ loggedInAfter

end Imap
