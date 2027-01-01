/-! # SMTP extensions and related services -/
namespace Smtp

/- RFC 1870 §6, verbatim:
   Servers MUST NOT use the SIZE parameter to determine end of
   content in the DATA command.
-/
/-- Changing a size declaration cannot change the end of DATA. -/
def SizeIndependent (endOfData : Nat → List UInt8 → Nat) : Prop :=
  ∀ a b content, endOfData a content = endOfData b content

/- RFC 6152 §3, verbatim:
   the server SMTP must deliver or relay the
   content in such a way as to preserve all bits in each octet.
-/
/-- Eight bit transport preserves the contents. -/
def EightBit (accepted relayed : List UInt8) : Prop := accepted = relayed

/- RFC 6152 §3, verbatim:
   the client SMTP must not, under any circumstances, attempt to
   transfer a content that contains characters outside of the US-ASCII
   octet range (hex 00-7F).
-/
/-- A seven bit hop forbids raw high bits. Any conversion must be lossless. -/
def SevenBitHop (wire original : List UInt8) (decode : List UInt8 → List UInt8) : Prop :=
  (∀ x ∈ wire, x < 128) ∧ decode wire = original

/- RFC 2920 §3.2, verbatim:
   MUST respond to commands in the order they are received from
   the client.
-/
/-- Each reply group matches the corresponding command by position. -/
def Pipeline (sent answered : List Nat) : Prop := answered = sent

/- RFC 2920 §3.2, verbatim:
    (5)   MUST NOT buffer responses to EHLO, DATA, VRFY, EXPN, TURN,
          QUIT, and NOOP.

    (6)   MUST NOT buffer responses to unrecognized commands.
-/
/-- Flush at group boundaries, unknown verbs, and whenever there is no more input. -/
def Buffered (verb : String) (recognized inputPending buffered : Prop) : Prop :=
  buffered → recognized ∧ inputPending ∧
    verb ∉ ["EHLO","DATA","VRFY","EXPN","TURN","QUIT","NOOP"]

/- RFC 2920 §3.2, verbatim:
    (4)   MUST NOT, after issuing a positive response to a DATA command
          with no valid recipients and subsequently receiving an empty
          message, send any message whatsoever to anybody.
-/
/-- An empty message sent to finish an empty transaction cannot be delivered. -/
def EmptyTransaction (recipients octets deliveries : Nat) : Prop :=
  recipients = 0 → octets = 0 → deliveries = 0

/- RFC 3207 §4.2, verbatim:
   Upon completion of the TLS handshake, the SMTP protocol is reset to
   the initial state (the state in SMTP after a server issues a 220
   service ready greeting).
-/
/-- A TLS handshake discards all earlier peer knowledge on both sides. -/
def AfterTls (extensions pendingCommands : List String) (greeted authenticated : Bool) : Prop :=
  extensions = [] ∧ pendingCommands = [] ∧ greeted = false ∧ authenticated = false

/- RFC 3207 §4, verbatim:
   A server MUST NOT return the STARTTLS
   extension in response to an EHLO command received after a TLS
   handshake has completed.
-/
/-- STARTTLS ends its command group. Never negotiate twice. -/
def StartTls (tlsActive offered requested lastInGroup : Prop) : Prop :=
  (tlsActive → ¬offered ∧ ¬requested) ∧ (requested → lastInGroup)

/- RFC 4954 §4, verbatim:
   An AUTH command issued during a mail transaction MUST be
   rejected with a 503 reply.
-/
/-- Repeated authentication and authentication inside a transaction are sequencing errors. -/
def Auth (authenticated transaction : Prop) (reply : Nat) : Prop :=
  (authenticated ∨ transaction) → reply = 503

/- RFC 4954 §4, verbatim:
   MUST reject (and not ignore) any character not explicitly
   allowed by the BASE64 alphabet
-/
/-- Reject non-alphabet input, including whitespace. Padding belongs at the end. -/
def SaslData (alphabet : UInt8 → Prop) (wire : List UInt8) : Prop :=
  wire.length % 4 = 0 ∧ ∃ digits pad, wire = digits ++ pad ∧
    (∀ x ∈ digits, alphabet x) ∧ pad ∈ [[], [61], [61,61]]

/- RFC 2034 §4, verbatim:
   These codes must appear in all 2xx, 4xx, and 5xx response lines other
   than initial greeting and any response to HELO or EHLO.
-/
/-- Outside greetings the same enhanced status leads every applicable reply line. -/
def Enhanced (greeting : Prop) (code : Nat) (lines : List (Nat × Nat × Nat)) : Prop :=
  ¬greeting → code / 100 ∈ [2,4,5] → ∃ subject detail,
    lines ≠ [] ∧ ∀ line ∈ lines, line = (code / 100, subject, detail)

/- RFC 3463 §2, verbatim:
   Each numeric sub-code within the status-code MUST be expressed
   without leading zero digits.
-/
/-- No whitespace, signs or redundant zeroes. -/
def Status (c s d : Nat) (wire : String) : Prop :=
  c ∈ [2,4,5] ∧ s ≤ 999 ∧ d ≤ 999 ∧ wire = s!"{c}.{s}.{d}"

/- RFC 6531 §3.1, verbatim:
   Servers offering this extension MUST provide support for, and
   announce, the 8BITMIME extension [RFC6152].
-/
/-- Advertising SMTPUTF8 entails advertising eight bit transport. -/
def Advertise (features : List String) : Prop :=
  "SMTPUTF8" ∈ features → "8BITMIME" ∈ features

/- RFC 6531 §3.4, verbatim:
   the SMTPUTF8-aware SMTP client MUST supply
   the SMTPUTF8 parameter with the MAIL command.
-/
/-- Internationalized mail requires prior advertisement and a valueless flag. -/
def International (needed advertised supplied hasValue : Prop) : Prop :=
  (needed → supplied) ∧ (supplied → advertised ∧ ¬hasValue)

/- RFC 6531 §3.2, verbatim:
   SMTPUTF8-aware SMTP client MUST NOT transmit an internationalized
   email address and MUST NOT transmit a mail message containing
   internationalized mail headers as described in RFC 6532 [RFC6532] at
   any level within its MIME structure [RFC2045].
-/
/-- Without SMTPUTF8 every envelope address and every transmitted header
in the entire MIME tree must be ASCII. -/
def LegacyTransport (advertised : Prop) (addresses headers : List (List UInt8)) : Prop :=
  ¬advertised → ∀ xs ∈ addresses ++ headers, ∀ x ∈ xs, x < 128

/- RFC 3030 §2, verbatim:
   the receiver-SMTP MUST accept and discard the associated
   message data before sending the appropriate 5XX or 4XX code.
-/
/-- Even a refused chunk consumes the whole count. A failed transaction needs a reset. -/
def Chunk (count consumed reply : Nat) (success resetBeforeNext : Prop) : Prop :=
  count = consumed ∧ (success → reply = 250) ∧
    (¬success → reply / 100 ∈ [4,5] ∧ resetBeforeNext)

/- RFC 3461 §4.1, verbatim:
   the NEVER keyword MUST appear by
   itself.
-/
/-- NEVER cannot be combined with another notification condition. -/
def Notify (options : List String) : Prop :=
  options = ["NEVER"] ∨ (options ≠ [] ∧ ∀ x ∈ options, x ∈ ["SUCCESS","FAILURE","DELAY"])

/- RFC 3461 §4.5, verbatim:
   The RET and ENVID parameters MUST NOT appear more than once each in
   any single MAIL command.
-/
/-- Each DSN envelope parameter occurs at most once per command. -/
def Once (mail rcpt : List String) : Prop :=
  mail.count "RET" ≤ 1 ∧ mail.count "ENVID" ≤ 1 ∧
  rcpt.count "NOTIFY" ≤ 1 ∧ rcpt.count "ORCPT" ≤ 1

/- RFC 3464 §2.3.2, verbatim:
   The Final-Recipient field indicates the recipient for which this set
   of per-recipient fields applies.
-/
/-- Each delivery block reports the final address, action and status. -/
def RecipientBlock (names : List String) : Prop :=
  names.count "Final-Recipient" = 1 ∧ names.count "Action" = 1 ∧ names.count "Status" = 1

/- RFC 3464 §2, verbatim:
   MUST use a NULL return address, i.e., "MAIL FROM:<>".
-/
/-- A delivery report goes back to the sender with no reverse path. -/
def Report (sender destination reversePath : String) : Prop :=
  sender ≠ "" ∧ destination = sender ∧ reversePath = ""

/- RFC 6409 §4.3, verbatim:
   The MSA MUST, by default, issue an error response to the MAIL command
   if the session has not been authenticated using [SMTP-AUTH], unless
   it has already independently established authentication or
   authorization
-/
/-- Submission requires authorization by default and qualified envelope domains. -/
def Submission (accepted authenticated authorized qualified : Prop) : Prop :=
  accepted → (authenticated ∨ authorized) ∧ qualified

/- RFC 6409 §3.2, verbatim:
   Note that a null return path, that is, MAIL FROM:<>, is permitted and
   MUST NOT, in itself, be cause for rejecting a message.
-/
/-- A refusal of a submission with a null path must have another cause. -/
def NullReturn (sender : String) (rejected otherCause : Prop) : Prop :=
  sender = "" → rejected → otherCause

/- RFC 6409 §4.2, verbatim:
   If the MSA examines or alters the message text in any way, except to
   add trace header fields [SMTP-MTA], it MUST ensure that all domains
   in address header fields are fully qualified.
-/
/-- Check the envelope and, when examining a submission, its address fields. -/
def Domains (qualified : String → Prop) (envelope headers : List String)
    (examined : Prop) : Prop :=
  (∀ d ∈ envelope, qualified d) ∧ (examined → ∀ d ∈ headers, qualified d)

/- RFC 2033 §4.2, verbatim:
   the server returns one reply
   for each previously successful RCPT command in the mail transaction,
   in the order that the RCPT commands were issued.
-/
/-- Preserve successful recipients including duplicates in LMTP final replies. -/
def Lmtp (accepted : List String) (finals : List (String × Nat)) : Prop :=
  accepted ≠ [] ∧ finals.map Prod.fst = accepted

end Smtp
