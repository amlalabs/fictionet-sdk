/-! # Internet message syntax
Lines here exclude their terminating CRLF. Header names for counting
have already been compared without regard to ASCII case. -/
namespace Mail

/- RFC 5322 §2.3, verbatim:
   CR and LF MUST only occur together as CRLF; they MUST NOT appear
   independently in the body.
-/
/-- Body text cannot contain a stray carriage return or line feed. -/
def BodyLine (xs : List UInt8) : Prop :=
  13 ∉ xs ∧ 10 ∉ xs ∧ xs.length ≤ 998

/- RFC 5322 §2.2, verbatim:
   field name MUST be composed of printable US-ASCII characters (i.e.,
   characters that have values between 33 and 126, inclusive), except
   colon.
-/
/-- Even international mail uses ASCII field names. -/
def FieldName (xs : List UInt8) : Prop :=
  xs ≠ [] ∧ ∀ x ∈ xs, 33 ≤ x ∧ x ≤ 126 ∧ x ≠ 58

/- RFC 5322 §2.2.3, verbatim:
   Subject: This
    is a test
-/
/-- A continuation starts with white space. Unfolding removes just the CRLF. -/
def Unfolds (head : List UInt8) (tails : List (List UInt8)) (value : List UInt8) : Prop :=
  (∀ t ∈ tails, t.head? = some 32 ∨ t.head? = some 9) ∧ value = head ++ tails.flatten

/- RFC 5322 §3.3, verbatim:
   A date-time specification MUST be semantically valid.  That is, the
   day-of-week (if included) MUST be the day implied by the date, the
   numeric day-of-month MUST be between 1 and the number of days allowed
   for the specified month (in the specified year), the time-of-day MUST
   be in the range 00:00:00 through 23:59:60 (the number of seconds
   allowing for a leap second; see [RFC1305]), and the last two digits
   of the zone MUST be within the range 00 through 59.
-/
/-- Check the civil date against the calendar and allow a leap second. -/
def DateTime (days weekday : Nat → Nat → Nat) (year month day hour minute second zone : Nat)
    (supplied : Option Nat) : Prop :=
  year ≥ 1900 ∧ 1 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧ day ≤ days year month ∧
  hour < 24 ∧ minute < 60 ∧ second ≤ 60 ∧ zone % 100 < 60 ∧
  (supplied = none ∨ supplied = some ((weekday year month + day - 1) % 7))

/- RFC 5322 §3.4, verbatim:
   address         =   mailbox / group

   mailbox         =   name-addr / addr-spec
-/
/-- A group can be empty. Its members are mailboxes, so groups cannot nest. -/
inductive Address (Phrase Mailbox : Type) where
  | single (box : Mailbox)
  | group (name : Phrase) (members : List Mailbox)

/- RFC 5322 §3.6, verbatim:
   The only required header fields are the origination date field and
   the originator address field(s).
-/
/-- Each author list has one or more authors. Several authors require a sender. -/
def Origin (dates fromFields authors senders : Nat) : Prop :=
  dates = 1 ∧ fromFields = 1 ∧ authors ≥ 1 ∧ senders ≤ 1 ∧ (authors > 1 → senders = 1)

/- RFC 5322 §3.6, verbatim:
   the trace header fields and resent
   header fields MUST NOT be reordered
-/
/-- The relative order of trace and resent fields survives transport.
New trace fields can be prepended. -/
def KeepsTrace (before after : List String) : Prop := ∃ added, after = added ++ before

/- RFC 5322 §3.6.4, verbatim:
   The "References:" field will contain the contents of the parent's
   "References:" field (if any) followed by the contents of the parent's
   "Message-ID:" field (if any).
-/
/-- When references are absent, a single parent's reply target takes their place. -/
def references (refs replyTo : List String) (parent : Option String) : List String :=
  (if refs.isEmpty && replyTo.length == 1 then replyTo else refs) ++ parent.toList

/- RFC 5322 §3.6.4, verbatim:
   The message identifier (msg-id) itself MUST be a globally unique
-/
/-- Two distinct message versions never receive the same identifier. -/
def Unique {Version : Type} (assign : Version → String) : Prop :=
  ∀ x y, assign x = assign y → x = y

/- RFC 5322 §4, verbatim:
   forms MUST NOT be generated according to the grammar in section 3,
   they MUST be accepted and parsed by a conformant receiver.
-/
/-- Obsolete productions are input only. -/
def Syntax {α : Type} (modern obsolete reads writes : α → Prop) : Prop :=
  ∀ x, ((modern x ∨ obsolete x) → reads x) ∧ (writes x → modern x)

/- RFC 5322 §4.3, verbatim:
   encountered with a value between 50 and 99, or any three digit year
   is encountered, the year is interpreted by adding 1900.
-/
/-- Two digit years turn at 50. Three digit years always count from 1900. -/
def fullYear (digits n : Nat) : Nat :=
  if digits = 2 && n < 50 then 2000 + n else if digits < 4 then 1900 + n else n

/- RFC 6532 §3.2, verbatim:
   atext   =/  UTF8-non-ascii
-/
/-- International atoms additionally accept non-ASCII Unicode scalars. -/
def InternationalAtom (ascii : Char → Prop) (c : Char) : Prop :=
  ascii c ∨ c.toNat ≥ 128

/- RFC 6532 §3.4, verbatim:
   specification changes the former limit to 998 octets.
-/
/-- The hard limit counts octets. The recommended width counts characters. -/
def Width (line : String) : Prop := line.utf8ByteSize ≤ 998
def RecommendedWidth (line : String) : Prop := line.length ≤ 78

/- RFC 6532 §3.7, verbatim:
   Internationalized messages in this format MUST only be transmitted as
   authorized by [RFC6531] or within a non-SMTP environment that
   supports these messages.
-/
/-- International mail needs transport permission and an encoding on a seven bit path. -/
def Global (smtp permitted otherSupports sevenOnly encoded : Prop) : Prop :=
  ((smtp → permitted) ∧ (¬smtp → otherSupports)) ∧ (sevenOnly → encoded)

/- RFC 5322 §3.2.3, verbatim:
   dot-atom-text   =   1*atext *("." 1*atext)
-/
/-- Every dot separates two nonempty runs of atom characters. -/
def DotAtom (atext : Char → Prop) (s : String) : Prop :=
  ∀ part ∈ s.splitOn ".", part ≠ "" ∧ ∀ c ∈ part.toList, atext c

/- RFC 5322 §3.2.4, verbatim:
   A quoted-string is treated as a unit.
-/
/-- The content between the quotes consists of white space, ordinary
quoted text, and escaped characters. Delimiters inside it are data. -/
inductive QuotedContent (qtext quotedPair : Char → Prop) (fws : List Char → Prop) :
    List Char → Prop where
  | empty : QuotedContent qtext quotedPair fws []
  | ws (s) (h : fws s) : QuotedContent qtext quotedPair fws s
  | ordinary (s c tail) (h : s = [] ∨ fws s) (hc : qtext c)
      (ht : QuotedContent qtext quotedPair fws tail) :
      QuotedContent qtext quotedPair fws (s ++ c :: tail)
  | escaped (s c tail) (h : s = [] ∨ fws s) (hc : quotedPair c)
      (ht : QuotedContent qtext quotedPair fws tail) :
      QuotedContent qtext quotedPair fws (s ++ '\\' :: c :: tail)

/- RFC 5322 §3.4.1, verbatim:
   addr-spec       =   local-part "@" domain
-/
/-- A local part can be quoted. A domain can be a literal. Obsolete
forms are additional alternatives in the reception grammar. -/
def AddrSpec (dot quoted literal oldLocal oldDomain : String → Prop)
    (reading : Prop) (wire : String) : Prop :=
  ∃ left right, wire = left ++ "@" ++ right ∧
    (dot left ∨ quoted left ∨ (reading ∧ oldLocal left)) ∧
    (dot right ∨ literal right ∨ (reading ∧ oldDomain right))

/- RFC 5322 §3.6.4, verbatim:
   msg-id          =   [CFWS] "<" id-left "@" id-right ">" [CFWS]
-/
/-- After removing outside comments and folding white space the brackets remain. -/
def MessageId (left right : String → Prop) (wire : String) : Prop :=
  ∃ a b, left a ∧ right b ∧ wire = "<" ++ a ++ "@" ++ b ++ ">"

/- RFC 5322 §3.6.6, verbatim:
   When resent fields are used, the "Resent-From:" and "Resent-Date:"
   fields MUST be sent.
-/
/-- Each resending supplies a new author and date. Reply selection ignores these fields. -/
def Resent (block : List String) (authors : Nat) (original reply : List String) : Prop :=
  block.count "resent-from" = 1 ∧ block.count "resent-date" = 1 ∧
  (authors > 1 → block.count "resent-sender" = 1) ∧ reply = original

/- RFC 6532 §3.6, verbatim:
   Processors that elect to
   decode encoded-words MUST NOT generate syntactically invalid fields.
-/
/-- Replacing a word in a structured field must preserve validity. -/
def Replaced (valid : String → Prop) (generated : Option String) : Prop :=
  ∀ s, generated = some s → valid s

end Mail
