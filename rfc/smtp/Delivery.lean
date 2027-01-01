/-! # Reporting delivery -/
namespace Delivery

/- RFC 3461 §6.1, verbatim:
   When transmitting a DSN via SMTP, the RET parameter MUST NOT
   be used.
-/
/-- A DSN never asks for another DSN and returns to the envelope sender. -/
def Envelope (original sender recipient : String) (ret notify : Option String) : Prop :=
  original ≠ "" ∧ recipient = original ∧ sender = "" ∧ ret = none ∧
  (notify = none ∨ notify = some "NEVER")

/- RFC 3461 §5.2.3, verbatim:
   If the NOTIFY parameter was supplied for that recipient, with an
   esmtp-value containing the SUCCESS keyword, the MTA MUST issue a
   "delivered" DSN for that recipient.
-/
/-- Delivery reports require a success request and a return path. -/
def Delivered (sender : String) (notify : List String) (issued : Prop) : Prop :=
  issued ↔ sender ≠ "" ∧ "SUCCESS" ∈ notify

/- RFC 3461 §5.2.2, verbatim:
   ENVID, NOTIFY, RET, or ORCPT parameters MUST NOT be issued when
   relaying the message.
-/
/-- Strip the extension parameters on a hop without the extension. -/
def LegacyHop (parameters : List String) : Prop :=
  ∀ name ∈ ["ENVID","NOTIFY","RET","ORCPT"], name ∉ parameters

/- RFC 3461 §5.2.8, verbatim:
   the DSN SHOULD NOT contain information for recipients for whom
   DSNs would not otherwise have been issued.
-/
/-- Grouping reports should not disclose another recipient. -/
def Private (eligible reported : List String) : Prop :=
  ∀ r ∈ reported, r ∈ eligible

/- RFC 3461 §6.3, verbatim:
   If no ORCPT parameter was provided
   for this recipient, the Original-Recipient field MUST NOT
   appear.
-/
/-- Copy the decoded envelope parameters, including their absence and case. -/
def Original (envid orcpt envelopeId originalRecipient : Option String) : Prop :=
  envid = envelopeId ∧ orcpt = originalRecipient

/- RFC 3461 §6.3, verbatim:
   The Final-Recipient field MUST be supplied.  It MUST contain the
   recipient address from the message envelope.
-/
/-- A traditional ASCII SMTP delivery names the exact envelope address. -/
def FinalRecipient (address kind value : String) : Prop :=
  kind = "rfc822" ∧ value = address

/- RFC 3461 §6.3, verbatim:
   the Remote-MTA field MUST be supplied
   for each of those recipients.
-/
/-- An SMTP relay attempt names the remote host and protocol diagnostic. -/
def Relay (remote diagnostic : Option (String × String)) : Prop :=
  ∃ host reply, remote = some ("dns",host) ∧ diagnostic = some ("smtp",reply)

/- RFC 3464 §2, verbatim:
   A DSN is a MIME message with a top-level content-type of
   multipart/report (defined in [REPORT]).
-/
/-- The human explanation precedes the status part, then optionally the returned mail. -/
def Structure (media reportType : String) (parts : List String) (human : String → Prop) : Prop :=
  media = "multipart/report" ∧ reportType = "delivery-status" ∧
  ∃ first rest, human first ∧ parts = first :: "message/delivery-status" :: rest ∧ rest.length ≤ 1

/- RFC 3464 §2.1, verbatim:
   "7bit" encoding is sufficient and
   MUST be used to maintain readability
-/
/-- The status part is readable over seven bit transport. -/
def Encoding (transfer : String) : Prop := transfer = "7bit"

/- RFC 6533 §3, verbatim:
   MUST accept a UTF-8 address
   type in the ORCPT parameter including 8-bit UTF-8 characters.
-/
/-- A server offering both extensions accepts the international address type. -/
def OriginalUtf8 (dsn smtpUtf8 accepts : Prop) : Prop :=
  dsn ∧ smtpUtf8 → accepts

/- RFC 6533 §3, verbatim:
   QCHAR              = %x21-2a / %x2c-3c / %x3e-5b / %x5d-7e
-/
/-- A raw ORCPT character excludes ASCII controls, space, backslash,
plus and equals. Non-ASCII text requires the international extension. -/
def Unescaped (smtpUtf8 : Prop) (c : Char) : Prop :=
  (33 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c.toNat ∉ [43,61,92]) ∨
  (smtpUtf8 ∧ c.toNat ≥ 128)

/- RFC 6533 §3, verbatim:
   However, if an address is labeled with the UTF-8
   address type but does not conform to utf-8 syntax, then it MUST be
   copied into the message/global-delivery-status field without
   alteration.
-/
/-- Keep an ill-formed original address intact in the international report. -/
def PreserveOriginal (valid : Prop) (received reported : String) : Prop :=
  ¬valid → reported = received

/- RFC 6533 §4.1, verbatim:
   All instances of "Localized-Diagnostic:"
   MUST use different language tags.
-/
/-- A language can occur at most once per set of localized diagnostics. -/
def Languages (tags : List String) : Prop := (tags.map String.toLower).Nodup

/- RFC 6533 §4.4, verbatim:
   implementations processing multipart/report MUST expect any
   combinations of the 6 media types mentioned above inside a multipart/
   report media type.
-/
/-- The status and returned message can independently use the global types. -/
def Media (status returned : String) : Prop :=
  status ∈ ["message/delivery-status","message/global-delivery-status"] ∧
  returned ∈ ["message/rfc822","message/global","text/rfc822-headers","message/global-headers"]

/- RFC 6533 §4.5, verbatim:
   the
   undeliverable body part and headers MUST be encoded using a 7-bit
   Content-Transfer-Encoding
-/
/-- When the return route has no SMTPUTF8, encode the returned international mail. -/
def ReturnEncoding (smtpUtf8 : Prop) (encoding : String) : Prop :=
  ¬smtpUtf8 → encoding ∈ ["base64","quoted-printable"]

end Delivery
