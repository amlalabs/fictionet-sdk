import Http1Reference.Lang

/-! # The lines of a section: the reference

`crates/protocols/http1/src/http1/lines.rs` finds the lines of a head or of a
trailer section (RFC 9112 2.1, 2.2, 5, 7.1.2) and stops at the first octet
that settles the section: its end, an LF with no CR before it, a request-line
the server will not read (RFC 9112 3), or a size limit passed (RFC 9110 5.4,
RFC 9112 9.5). This file says what that is, on octets, with no translation in
sight:

* `split` cuts octets into lines ended by CRLF, and the unfinished line;
* `verdictAt` says whether a prefix is settled, and how, from its lines;
* `ref` is the verdict at the shortest settled prefix, or the verdict on the
  unfinished line when none is, with the lines found up to there.

A field line over its limit is judged when it ends or when the octets run
out, not at the octet that passes the limit: a reader that has not seen the
end of a line knows its length only as far as it has read. Every other limit
is judged at the octet that passes it.

Imports no translation. -/

namespace Http1BridgeLinesFacts

open Http1Spec Http1Spec.Ref

set_option autoImplicit false

/-! ## What a section may hold -/

/-- The bounds on a section, as the scanner is given them (`lines::Bounds`),
and whether it starts with a start-line (`Scanner::new`). -/
structure LB where
  /-- A start-line comes first (a head); none does in a trailer section. -/
  startLine : Bool
  /-- Empty lines ignored before the start-line (RFC 9112 2.2). -/
  empties : Nat
  /-- The start-line is a request-line, judged by its words while
  unfinished (RFC 9112 3). -/
  words : Bool
  maxMethod : Nat
  maxTarget : Nat
  /-- The section limit counts from the first octet, start-line included. -/
  whole : Bool
  /-- The largest section. -/
  maxSection : Nat
  /-- A head counts its closing empty line; a trailer section does not. -/
  countsEnd : Bool
  /-- The longest field line. -/
  maxLine : Nat
  /-- An LF with no CR before it is reported whatever limit it passes. -/
  lfFirst : Bool

/-- The sections the decoder reads: a request head (a request-line judged by
its words, limits on the field section only), a response head (one limit
on the whole head), and a trailer section (no start-line). -/
def LB.Profile (B : LB) : Prop :=
  (B.startLine = true ∧ B.words = true ∧ B.whole = false) ∨
    (B.startLine = true ∧ B.words = false ∧ B.whole = true) ∨
    B.startLine = false

/-! ## Lines -/

/-- One octet more: a line ends at an LF with a CR before it; an LF with no
CR before it ends no line, so nothing after it is lines. -/
def splitStep : Option (List Bytes × Bytes) → Byte → Option (List Bytes × Bytes)
  | none, _ => none
  | some (ls, t), x =>
    if x == bLF then
      if t.getLast? == some bCR then some (ls ++ [t.dropLast], []) else none
    else some (ls, t ++ [x])

/-- The lines ended by CRLF, oldest first, without their CRLF, and the
octets after the last of them; none when an LF has no CR before it. -/
def split (s : Bytes) : Option (List Bytes × Bytes) := s.foldl splitStep (some ([], []))

/-- Where line `i` starts, after the lines before it and their CRLF. -/
def off (ls : List Bytes) (i : Nat) : Nat := ((ls.take i).map (fun l => l.length + 2)).sum

/-- The empty lines ignored before the start-line. -/
def skipped (B : LB) (ls : List Bytes) : Nat :=
  if B.startLine then min B.empties (ls.takeWhile (fun l => l.isEmpty)).length else 0

/-- The start-line is in, or the section has none. -/
def started (B : LB) (ls : List Bytes) : Bool := !B.startLine || decide (skipped B ls < ls.length)

/-- The field lines among the lines. -/
def fieldLines (B : LB) (ls : List Bytes) : List Bytes :=
  if B.startLine then ls.drop (skipped B ls + 1) else ls

/-- Where the field lines start. -/
def fieldStart (B : LB) (ls : List Bytes) : Nat :=
  if B.startLine then off ls (skipped B ls + 1) else 0

/-- Where the octets the section limit counts start: the first octet after
the ignored empty lines when the limit counts the whole head, else the first
field line. -/
def sec (B : LB) (ls : List Bytes) : Nat :=
  if B.startLine && B.whole then off ls (skipped B ls) else fieldStart B ls

/-- The octets of a section read so far that its limit counts, its lines `ls`
and unfinished line `t`: all of them, but for a CR alone at the start of a line
of a trailer section, which can still begin its closing CRLF (RFC 9112 7.1.2,
`ChunkedTrailerPart`). -/
def size (B : LB) (ls : List Bytes) (t : Bytes) : Nat :=
  off ls ls.length + t.length - sec B ls - (if !B.countsEnd && t == [bCR] then 1 else 0)

/-- A field line with no CR that does not start with whitespace came before:
from then on every field line counts against the line limit
(`FieldLineTooLong`). -/
def proper (B : LB) (ls : List Bytes) : Bool :=
  (fieldLines B ls).any (fun l => !l.contains bCR && !startsWs l)

/-- The octets of a line before its first CR. -/
def clean (l : Bytes) : Nat := (l.takeWhile (· != bCR)).length

/-- Field line `l`, after the lines `ls`, is over the line limit. -/
def lineOver (B : LB) (ls : List Bytes) (l : Bytes) : Bool :=
  decide (clean l > B.maxLine) && (proper B ls || !startsWs l)

/-- An unfinished line without a last CR, which can still begin its CRLF. -/
def open_ (t : Bytes) : Bytes := if t.getLast? == some bCR then t.dropLast else t

/-! ## Request-lines a server will not read -/

/-- What rules out a request-line (`lines::StartFlaw`). -/
inductive Flaw where
  | method
  | target
  | bad
deriving DecidableEq, Repr

/-- What the octets `w` of a request-line already rule out, as RFC 9112 3
reads them with the server's limits: a first word longer than any method,
a token up to the octet that passed the limit (`methodTooLong`), or no token
there (`badRequestLine`); a second word longer than any target after a method, with
no CR up to the octet that passed the limit (`targetTooLong`); a second word
that long otherwise, or more than an HTTP-version after the second SP
(`badRequestLine`). -/
def flaw (B : LB) (w : Bytes) : Option Flaw :=
  let m := w.takeWhile (· != bSP)
  if m.length > B.maxMethod then
    if (w.take (B.maxMethod + 1)).all isTchar then some .method else some .bad
  else
    match w.dropWhile (· != bSP) with
    | [] => none
    | _ :: r1 =>
      if (r1.takeWhile (· != bSP)).length > B.maxTarget then
        if tokenB m && !(w.take (m.length + B.maxTarget + 2)).contains bCR then some .target
        else some .bad
      else
        match r1.dropWhile (· != bSP) with
        | [] => none
        | _ :: v => if v.length > 8 then some .bad else none

/-! ## Settled prefixes -/

/-- How a section settles (`lines::Found` without `More`). -/
inductive Out where
  /-- It ends after this many octets, within its limit. -/
  | done (n : Nat)
  /-- It ends after this many octets, past its limit. -/
  | doneOver (n : Nat)
  /-- An LF with no CR before it. -/
  | bareLF
  /-- An LF with no CR before it, the section or the line it ends past its limit. -/
  | bareLFOver
  /-- A request-line the server will not read. -/
  | start (f : Flaw)
  /-- The section, or a field line in it, is past its limit. -/
  | tooLarge
  /-- Not settled. -/
  | more
deriving DecidableEq, Repr

/-- The verdict on octets `p` and the LF after them, when that LF has no CR
before it and `p` cuts into lines `ls` and the unfinished line `t`. -/
def bareVerdict (B : LB) (ls : List Bytes) (t : Bytes) : Out :=
  if B.startLine && B.words && !started B ls then
    match flaw B t with
    | some f => .start f
    | none => .bareLF
  else if started B ls && !B.lfFirst &&
      (decide (off ls ls.length + t.length + 1 - sec B ls > B.maxSection) || lineOver B ls t) then
    .bareLFOver
  else .bareLF

/-- The verdict when the octets, `n` of them, end with the CRLF of line `l`
after the lines `ls0`. -/
def closeVerdict (B : LB) (ls0 : List Bytes) (l : Bytes) (n : Nat) : Option Out :=
  if started B ls0 then
    if l.isEmpty then
      let counted := (if B.countsEnd then n else n - 2) - sec B ls0
      some (if !B.whole && decide (counted > B.maxSection) then .doneOver n else .done n)
    else if lineOver B ls0 l then some .tooLarge
    else if size B (ls0 ++ [l]) [] > B.maxSection then some .tooLarge
    else none
  else if !started B (ls0 ++ [l]) then none
  else if B.words then (flaw B l).map .start
  else if size B (ls0 ++ [l]) [] > B.maxSection then some .tooLarge
  else none

/-- The verdict when the octets cut into lines `ls` and the unfinished line
`t`, not empty. -/
def openVerdict (B : LB) (ls : List Bytes) (t : Bytes) : Option Out :=
  if started B ls || B.whole then
    if size B ls t > B.maxSection then some .tooLarge else none
  else if B.words then (flaw B (open_ t)).map .start
  else none

/-- Whether the octets `s`, as a prefix of the section, settle it, and how.
`none` when they do not. Meant for the shortest prefix that does: then the
octet that settles it is the last. -/
def verdictAt (B : LB) (s : Bytes) : Option Out :=
  match split s with
  | none =>
    match split s.dropLast with
    | some (ls, t) => some (bareVerdict B ls t)
    | none => none
  | some (ls, t) =>
    if t.isEmpty && !ls.isEmpty then
      -- the last octet ends the last line
      closeVerdict B ls.dropLast ls.getLast! s.length
    else openVerdict B ls t

/-- The verdict when no prefix of `s` settles the section: the unfinished
field line is over its limit, or nothing is settled yet. -/
def endVerdict (B : LB) (s : Bytes) : Out :=
  match split s with
  | some (ls, t) => if started B ls && lineOver B ls t then .tooLarge else .more
  | none => .more

/-- The shortest prefix of `s` that settles the section, of length at least
`k`: its length and how it settles it. -/
def firstFrom (B : LB) (s : Bytes) : Nat → Nat → Option (Nat × Out)
  | 0, _ => none
  | fuel + 1, k =>
    if k > s.length then none
    else
      match verdictAt B (s.take k) with
      | some v => some (k, v)
      | none => firstFrom B s fuel (k + 1)

/-- The shortest prefix of `s` that settles the section. -/
def first (B : LB) (s : Bytes) : Option (Nat × Out) := firstFrom B s (s.length + 1) 1

/-- The lines of the octets `s` a scan stopped at, after it found `v`:
the start-line, if read, and the field lines, each with where it starts.
A field line that settles the section (the empty line, a line over its limit)
is not among them. -/
structure Found where
  out : Out
  start : Option (Nat × Bytes)
  fields : List (Nat × Bytes)
deriving DecidableEq, Repr

/-- The start-line and field lines of lines `ls`, with their offsets. -/
def placed (B : LB) (ls : List Bytes) : Option (Nat × Bytes) × List (Nat × Bytes) :=
  let st :=
    if B.startLine && started B ls then
      some (off ls (skipped B ls), ls.getD (skipped B ls) [])
    else none
  let fs := (fieldLines B ls).zipIdx.map
    (fun (l, i) => (off ls (i + (if B.startLine then skipped B ls + 1 else 0)), l))
  (st, fs)

/-- The lines up to a prefix `p` that settled the section with `v`. -/
def linesAt (B : LB) (p : Bytes) (v : Out) : Option (Nat × Bytes) × List (Nat × Bytes) :=
  match split p with
  | none =>
    match split p.dropLast with
    | some (ls, _) => placed B ls
    | none => (none, [])
  | some (ls, t) =>
    match v with
    | .start _ => (none, [])
    | _ =>
      if t.isEmpty && !ls.isEmpty && started B ls.dropLast then
        -- the line that settled it is not kept
        match v with
        | .done _ | .doneOver _ => placed B ls.dropLast
        | _ =>
          if lineOver B ls.dropLast ls.getLast! then placed B ls.dropLast else placed B ls
      else placed B ls

/-- What a scan of the section's first octets `s` finds (`Scanner::scan`
from `Scanner::new`, on `s` given at once or in any pieces). -/
def ref (B : LB) (s : Bytes) : Found :=
  match first B s with
  | some (k, v) =>
    let (st, fs) := linesAt B (s.take k) v
    ⟨v, st, fs⟩
  | none =>
    let v := endVerdict B s
    let (st, fs) := linesAt B s v
    ⟨v, st, fs⟩

end Http1BridgeLinesFacts
