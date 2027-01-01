/-! # SMTP
A transaction records the reverse path (possibly empty) and the
successful forward paths in order. A trace here records successful
commands only. Reply rules also cover refusals. -/
namespace Smtp
abbrev Line := List UInt8

/- RFC 5321 §4.1.4, verbatim:
   Once started, a mail transaction consists
   of a transaction beginning command, one or more RCPT commands, and a
   DATA command, in that order.
-/
/-- Successful transactions start after the greeting. A new greeting or
reset abandons the envelope. The final DATA reply ends the transaction. -/
inductive Phase where
  | initial
  | ready
  | envelope (sender : String) (recipients : List String)
  | data
  | closed

inductive Transition : Phase → String → Phase → Prop where
  | hello (p) (h : p ≠ .closed) (d : p ≠ .data) : Transition p "EHLO" .ready
  | mail (s) : Transition .ready "MAIL" (.envelope s [])
  | rcpt (s rs r) : Transition (.envelope s rs) "RCPT" (.envelope s (rs ++ [r]))
  | data (s r rs) : Transition (.envelope s (r :: rs)) "DATA" .data
  | final : Transition .data "." .ready
  | reset (s rs) : Transition (.envelope s rs) "RSET" .ready
  | quit (p) (h : p ≠ .closed) (d : p ≠ .data) : Transition p "QUIT" .closed

/- RFC 5321 §3.3, verbatim:
   MUST NOT be sent unless a 354 reply is received.
-/
/-- A positive intermediate DATA reply is required before transmitting content. -/
def MaySendData (reply : Nat) : Prop := reply = 354

/- RFC 5321 §4.1.1.4, verbatim:
   the sequence "<LF>.<LF>" (bare line
   feeds, without carriage returns) MUST NOT be treated as equivalent to
   <CRLF>.<CRLF> as the end of mail data indication.
-/
/-- Only a whole period line at a CRLF boundary ends the data. -/
def Terminator (atLineStart : Prop) (wire : Line) : Prop :=
  atLineStart ∧ wire = [46,13,10]

/- RFC 5321 §4.5.2, verbatim:
   If it is a period, one additional
   period is inserted at the beginning of the line.
-/
/-- Double a leading period on transmission. Remove one on receipt. -/
def stuff (line : Line) : Line :=
  if line.head? = some 46 then 46 :: line else line

def receive (line : Line) : Option Line :=
  match line with
  | [46] => none
  | 46 :: xs => some xs
  | xs => some xs

/- RFC 5321 §4.2, verbatim:
   Every command MUST generate exactly one reply.
-/
/-- Count a multiline reply as one. All its lines have the same code. -/
def Replies (commands : Nat) (codes : List (List Nat)) : Prop :=
  codes.length = commands ∧ ∀ group ∈ codes,
    ∃ code, 200 ≤ code ∧ code < 600 ∧ group ≠ [] ∧ ∀ n ∈ group, n = code

/- RFC 5321 §4.5.3.1, verbatim:
   Every implementation MUST be able to receive objects of at least
-/
/-- Minimum supported octet counts. Line sizes include CRLF. -/
def Capacity (localPart domain path command reply text message recipients : Nat) : Prop :=
  localPart ≥ 64 ∧ domain ≥ 255 ∧ path ≥ 256 ∧ command ≥ 512 ∧ reply ≥ 512 ∧
  text ≥ 1000 ∧ message ≥ 65536 ∧ recipients ≥ 100

/- RFC 5321 §4.5.3.2, verbatim:
   An SMTP client MUST provide a timeout mechanism.
-/
/-- Each command has its own finite positive timeout. -/
def Timeout (commands : List String) (seconds : String → Nat) : Prop :=
  ∀ c ∈ commands, seconds c > 0

/- RFC 5321 §4.5.4.1, verbatim:
   The sender MUST delay retrying a particular destination after one
   attempt has failed.
-/
/-- Delay is mandatory. Thirty minutes between tries is the usual recommendation. -/
def Retry (failure next : Nat) : Prop := failure < next
def RecommendedRetry (failure next : Nat) : Prop := failure + 1800 ≤ next

/- RFC 5321 §5.1, verbatim:
   the "implicit MX" rule above applies only
   if there are no MX records present.
-/
/-- Only an empty successful MX answer implies the host itself. -/
def candidates (domain : String) (mx : List (Nat × String)) : List (Nat × String) :=
  if mx.isEmpty then [(0,domain)] else mx

/- RFC 5321 §5.1, verbatim:
   all records at that preference level and higher-numbered ones MUST be
   discarded from consideration.
-/
/-- Discard all routes no better than a route to this relay. Retain all
others in preference order. Random tie breaking may give any permutation. -/
def Routes (own : String → Bool) (mx order : List (Nat × String)) : Prop :=
  let usable := mx.filter fun x => mx.all fun y => !own y.2 || x.1 < y.1
  order.Perm usable ∧ order.Pairwise (fun a b => a.1 ≤ b.1) ∧ order ≠ []

/- RFC 7505 §3, verbatim:
   A domain that advertises a null MX MUST NOT advertise any other MX
   RR.
-/
/-- A null MX stands alone and names no delivery host. -/
def NullMx (mx : List (Nat × String)) : Prop := mx = [(0,".")]

end Smtp
