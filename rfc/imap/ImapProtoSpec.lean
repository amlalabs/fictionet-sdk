/-!
# IMAP octets, commands and mailbox state

Scope is a client and a server, with a mailbox history supplied separately.
The predicates below concern framing, command order, and the effects of
successful commands. See also ImapExtensions and the scope notes.
-/

namespace Imap

abbrev Bytes := List UInt8

/- RFC 9051 §9, verbatim:
   tag             = 1*<any ASTRING-CHAR except "+">
-/
/-- A tag is nonempty. Unlike an atom it may contain a right bracket. -/
def Tag (t : Bytes) : Prop :=
  t ≠ [] ∧ ∀ c ∈ t, 32 < c ∧ c < 127 ∧
    c ∉ [40, 41, 123, 37, 42, 34, 92, 43]

/- RFC 9051 §9, verbatim:
   number64        = 1*DIGIT
                       ; Unsigned 63-bit integer
-/
/-- A size uses decimal digits, with the upper bound applied to the value. -/
def Number64 (digits : Bytes) (n : Nat) : Prop :=
  digits ≠ [] ∧ (∀ d ∈ digits, 48 ≤ d ∧ d ≤ 57) ∧
  digits.foldl (fun x d => 10*x + (d.toNat - 48)) 0 = n ∧ n < 2^63

/- RFC 3501 §9, verbatim:
literal         = "{" number "}" CRLF *CHAR8
-/
/-- The length is an unsigned 32-bit number. CHAR8 excludes zero. -/
def Literal1 (body wire : Bytes) : Prop :=
  ∃ digits, Number64 digits body.length ∧ body.length < 2^32 ∧
    0 ∉ body ∧ wire = [123] ++ digits ++ [125,13,10] ++ body

/- RFC 9051 §9, verbatim:
   literal         = "{" number64 ["+"] "}" CRLF *CHAR8
-/
/-- The count covers the data only. Only literal8 can hold NUL. -/
def Literal (binary plus : Bool) (body wire : Bytes) : Prop :=
  ∃ digits, Number64 digits body.length ∧ (binary = true ∨ 0 ∉ body) ∧
    wire = (if binary then [126] else []) ++ [123] ++ digits ++
      (if plus then [43] else []) ++ [125,13,10] ++ body

/- RFC 7888 §5, verbatim:
   servers MUST NOT advertise both of these capabilities at the same
   time.
-/
/-- An advertisement chooses at most one literal extension. -/
def LiteralOffer (plus minus : Bool) : Prop := ¬ (plus ∧ minus)

/- RFC 7888 §3, verbatim:
   literal, and the server MUST treat the specified number of following
   octets and the following line (as defined in [RFC3501]) as part of
   the same command.
-/
/-- A non-synchronizing count binds even when the command has an error. -/
def ContinuedCommand (count : Nat) (after data tail : Bytes) : Prop :=
  after = data ++ tail ∧ data.length = count

/- RFC 9051 §4.3, verbatim:
   MUST NOT be larger than 4096 octets.  Any literal larger than 4096
   bytes MUST be sent as a synchronizing literal.
-/
/-- A client waits even for zero octets unless it uses an allowed plus.
LITERAL+ lifts the size restriction. A server never uses plus. -/
def MaySend (client rev2 plusOffer minusOffer plus gotContinuation : Bool)
    (size : Nat) : Prop :=
  if plus then client ∧ (plusOffer ∨ ((rev2 ∨ minusOffer) ∧ size ≤ 4096))
  else client → gotContinuation

/- RFC 7888 §5, verbatim:
   command, the tagged BAD response MUST contain the TOOBIG response
   code [RFC4469].
-/
/-- LITERAL- gives a particular error for excessive APPEND literals. -/
def OversizeAppend (size : Nat) (taggedBad tooBig : Bool) : Prop :=
  4096 < size → taggedBad → tooBig

/- RFC 9051 §9, verbatim:
   sequence-set    = (seq-number / seq-range) ["," sequence-set]
-/
/-- Each pair denotes an inclusive range in either direction.
A singleton has equal ends. An absent end denotes the largest number. -/
def Member (largest n : Nat) (ranges : List (Option Nat × Option Nat)) : Prop :=
  0 < n ∧ n ≤ largest ∧ ∃ r ∈ ranges,
    let a := r.1.getD largest
    let b := r.2.getD largest
    min a b ≤ n ∧ n ≤ max a b

/- RFC 9051 §2.3.1.1, verbatim:
   1.  Unique identifiers MUST be strictly ascending in the mailbox at
-/
/-- In sequence number order, every UID is positive and below UIDNEXT. -/
def Uids (ids : List Nat) (next : Nat) : Prop :=
  0 < next ∧ next < 2^32 ∧ ids.Pairwise (· < ·) ∧
  ∀ n ∈ ids, 0 < n ∧ n < next

/- RFC 9051 §2.3.1.1, verbatim:
       UID MUST NOT be reused under the same UIDVALIDITY value.
-/
/-- Without a new validity, new arrivals start at the previous prediction.
Only arrivals advance it. Old messages keep their immutable data. -/
def SameValidity (oldNext newNext : Nat) (added : List Nat)
    (before after : Nat → Option Bytes) : Prop :=
  (added = [] ↔ oldNext = newNext) ∧
  (∀ i ∈ added, oldNext ≤ i ∧ i < newNext) ∧
  ∀ i, i < oldNext → after i ≠ none → after i = before i

inductive State where
  | unauthenticated | authenticated | selected | logout
  deriving DecidableEq

/- RFC 9051 §3.1, verbatim:
   In the not authenticated state, the client MUST supply authentication
-/
/-- Commands with the same state restrictions are grouped together. -/
inductive StateChange : State → String → State → Prop where
  | login : StateChange .unauthenticated "LOGIN" .authenticated
  | auth : StateChange .unauthenticated "AUTHENTICATE" .authenticated
  | start : StateChange .unauthenticated "STARTTLS" .unauthenticated
  | select (s cmd) (h : s = .authenticated ∨ s = .selected)
      (m : cmd = "SELECT" ∨ cmd = "EXAMINE") : StateChange s cmd .selected
  | close (cmd) (m : cmd = "CLOSE" ∨ cmd = "UNSELECT") :
      StateChange .selected cmd .authenticated
  | logout (s) (h : s ≠ .logout) : StateChange s "LOGOUT" .logout

/- RFC 9051 §6.2.1, verbatim:
   2.  Extra data from the TCP buffer is thrown away.
-/
/-- Bytes past STARTTLS go to TLS or are discarded. Nothing reaches
a command parser. The client waits and forgets capabilities. -/
def Upgrade (extra toTls discarded : Bytes) (waited : Bool)
    (cached : List String) : Prop :=
  ((toTls = extra ∧ discarded = []) ∨ (discarded = extra ∧ toTls = [])) ∧
  waited ∧ cached = []

/- RFC 9051 §6.1.3, verbatim:
   the connection.  The server MUST send a BYE untagged response before
-/
/-- The BYE precedes tagged OK. Only then does the server close. -/
def Logout (bye ok close : Nat) : Prop := bye < ok ∧ ok < close

/- RFC 3501 §5.4, verbatim:
   timer MUST be at least 30 minutes.  The receipt of ANY command from
-/
/-- A rev1 inactivity logout needs at least half an hour of silence. -/
def Inactivity (elapsedSeconds : Nat) : Prop := 1800 ≤ elapsedSeconds

/- RFC 9051 §6.3.2, verbatim:
   Responses:    REQUIRED untagged responses:  FLAGS, EXISTS, LIST
                 REQUIRED OK untagged responses:  PERMANENTFLAGS,
                    UIDNEXT, UIDVALIDITY
-/
/-- A successful rev2 selection reports the name and all mailbox facts.
Rev1 instead reports RECENT and, where applicable, UNSEEN. -/
def Selection (rev2 examine writable hasUnseen : Bool)
    (facts : List String) (access : String) : Prop :=
  "FLAGS" ∈ facts ∧ "EXISTS" ∈ facts ∧ "PERMANENTFLAGS" ∈ facts ∧
  "UIDNEXT" ∈ facts ∧ "UIDVALIDITY" ∈ facts ∧
  (if rev2 then "LIST" ∈ facts else
    "RECENT" ∈ facts ∧ (hasUnseen → "UNSEEN" ∈ facts)) ∧
  access = (if examine || !writable then "READ-ONLY" else "READ-WRITE")

/- RFC 9051 §7.5.1, verbatim:
   An EXPUNGE response MUST NOT be sent when no command is in progress,
   nor while responding to a FETCH, STORE, or SEARCH command.
-/
/-- The exclusion concerns sequence commands, not the UID variants.
The next message immediately takes the removed message's number. -/
def Expunge (cmd : String) (seq : Nat) (before after : List Nat) : Prop :=
  cmd ∉ ["", "FETCH", "STORE", "SEARCH"] ∧
  0 < seq ∧ seq ≤ before.length ∧ after = before.eraseIdx (seq - 1)

/- RFC 9051 §6.3.12, verbatim:
   If the append is unsuccessful for any reason, the mailbox MUST be
-/
/-- APPEND is atomic. A missing destination cannot be created on the fly. -/
def Append (existsBefore success : Bool) (before after : List Bytes)
    (msg : Bytes) : Prop :=
  (success → existsBefore) ∧ after = (if success then before ++ [msg] else before)

/- RFC 9051 §9, verbatim:
   date-time       = DQUOTE date-day-fixed "-" date-month "-" date-year
                     SP time SP zone DQUOTE
-/
/-- A date-time uses a fixed width day, including a possible leading
space. Hour, minute and second fields each have two digits. -/
def DateWidths (day year hour minute second zone : Bytes) : Prop :=
  let digits := fun (l : Bytes) => ∀ c ∈ l, 48 ≤ c ∧ c ≤ 57
  (day.length = 2 ∧ (digits day ∨ day.head? = some 32 ∧ digits day.tail)) ∧
  year.length = 4 ∧ digits year ∧
  (∀ l ∈ [hour, minute, second], l.length = 2 ∧ digits l) ∧
  zone.length = 5 ∧ zone.head? ∈ [some 43, some 45] ∧ digits zone.tail

end Imap
