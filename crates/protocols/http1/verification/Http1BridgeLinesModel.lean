import Http1BridgeLinesLemmas
import Http1BridgeClass

/-! # The lines of a section: the scanner on octets

`crates/protocols/http1/src/http1/lines.rs`, read on spec octets with positions as
natural numbers: one definition per method of `Scanner`, written as the Rust
is. It is the middle of the bridge and in no statement:
`Http1BridgeLines` shows the translation computes these functions, and
`Http1BridgeLinesRef` shows they compute `ref`.

What differs from the Rust, and why it does not matter there:
* a sum is not cut at `usize::MAX`: every position is at most the slice's
  length, which is below `usize::MAX`, so a comparison with a position comes
  out the same;
* the rows found are a list, oldest first, where the Rust has a table and a
  count;
* the main loop takes fuel, and gives up with `more` when it runs out
  (`Http1BridgeLines` gives enough). -/

namespace Http1BridgeLinesModel

open Http1Spec Http1BridgeLinesFacts
open Http1Bridge (fieldByte wordByte)

set_option autoImplicit false

/-- Where the scan stands inside its line (`lines::Phase`). -/
inductive Ph where
  | plain
  | control
  | cr
  | bare
deriving DecidableEq, Repr

/-- A line found (`lines::Row`, the fields the scanner sets). -/
structure MRow where
  start : Nat
  stop : Nat
  clean : Bool
  bareCr : Bool
deriving DecidableEq, Repr

/-- `Row::EMPTY`. -/
def MRow.empty : MRow := ⟨0, 0, false, false⟩

/-- The scanner (`lines::Scanner`), with the rows it wrote. -/
structure MS where
  /-- `at`: octets looked at. -/
  pos : Nat
  line : Nat
  phase : Ph
  dirty : Bool
  bare : Bool
  firstCr : Nat
  empties : Nat
  started : Bool
  sect : Nat
  proper : Bool
  wordsAt : Nat
  spaces : Nat
  firstSp : Nat
  secondSp : Nat
  start : MRow
  rows : List MRow
deriving DecidableEq, Repr

/-- `Scanner::new`, with no row written. -/
def MS.new (startLine : Bool) : MS :=
  { pos := 0, line := 0, phase := .plain, dirty := false, bare := false, firstCr := 0,
    empties := 0, started := !startLine, sect := 0, proper := false, wordsAt := 0,
    spaces := 0, firstSp := 0, secondSp := 0, start := MRow.empty, rows := [] }

/-- `class::at`: the octet at a position, or 256 past the end. -/
def octet (w : Bytes) (i : Nat) : Nat :=
  match w[i]? with
  | some b => b.toNat
  | none => 256

/-- `class::scan` for a class: how many octets in it lead `l`. -/
def lead (p : Http1Spec.Byte → Bool) (l : Bytes) : Nat := (l.takeWhile p).length

/-- `class::part`: the octets from `a` up to `e`. -/
def range (w : Bytes) (a e : Nat) : Bytes := (w.take e).drop a

/-- `Scanner::may_end`. -/
def mayEnd (B : LB) (s : MS) : Bool :=
  if !s.started then !s.bare && !B.whole
  else if B.countsEnd then false
  else s.line + 1 == s.pos

/-- `Scanner::window`. -/
def window (B : LB) (w : Bytes) (s : MS) : Nat :=
  let e := if s.started || B.whole then s.sect + B.maxSection + 1
    else s.line + B.maxMethod + B.maxTarget + 12
  let e := if s.phase == .cr && e == s.pos && mayEnd B s then e + 1 else e
  min e w.length

/-- `Scanner::length`. -/
def length (s : MS) : Nat :=
  match s.phase with
  | .plain | .control => s.pos - s.line
  | .cr | .bare => s.firstCr

/-- `Scanner::line_over`; `first` is `class::at` of the line's first octet. -/
def lineOver (B : LB) (s : MS) (len first : Nat) : Bool :=
  decide (len > B.maxLine) && (s.proper || (first != 32 && first != 9))

/-- `Scanner::section_over`. -/
def sectionOver (B : LB) (s : MS) (e : Nat) : Bool :=
  let size := e - s.sect
  let size := if !B.countsEnd && s.phase == .cr && s.line + 1 == e && !s.bare then size - 1
    else size
  decide (size > B.maxSection)

/-- `Scanner::start_length`. -/
def startLength (s : MS) : Nat :=
  if s.phase == .cr then s.pos - s.line - 1 else s.pos - s.line

/-- `Scanner::cr_at`; `none` for `usize::MAX`, past every position. -/
def crAt (s : MS) : Option Nat :=
  match s.phase with
  | .plain | .control => none
  | .cr | .bare => some (s.line + s.firstCr)

/-- `Scanner::words`: the first two SP of the start-line before `upto`. -/
def words (w : Bytes) (upto : Nat) (s : MS) : MS :=
  if s.spaces < 2 ∧ s.wordsAt < upto then
    let i := s.wordsAt + lead (· != bSP) (range w s.wordsAt upto)
    if i < upto then
      words w upto
        { s with wordsAt := i + 1, spaces := s.spaces + 1,
                 firstSp := if s.spaces = 0 then i else s.firstSp,
                 secondSp := if s.spaces = 0 then s.secondSp else i }
    else { s with wordsAt := i }
  else s
termination_by upto - s.wordsAt

/-- `Scanner::start_flaw`. -/
def startFlaw (B : LB) (w : Bytes) (s : MS) (frm upto : Nat) (cr : Option Nat) : Option Flaw :=
  let methodEnd := if s.spaces = 0 then upto else s.firstSp
  if methodEnd - frm > B.maxMethod then
    if (range w frm (frm + B.maxMethod + 1)).all isTchar then some .method else some .bad
  else if s.spaces = 0 then none
  else
    let targetEnd := if s.spaces = 1 then upto else s.secondSp
    if targetEnd - s.firstSp - 1 > B.maxTarget then
      let token := s.firstSp != frm && (range w frm s.firstSp).all isTchar
      let passed := s.firstSp + B.maxTarget + 1
      let noCr := match cr with
        | none => true
        | some c => decide (c > passed)
      if token && noCr then some .target else some .bad
    else if s.spaces = 1 then none
    else if upto - s.secondSp - 1 > 8 then some .bad
    else none

/-- `Scanner::stop`. -/
def stop (w : Bytes) (s : MS) (e : Nat) : Out × MS :=
  if s.pos ≥ e then (.more, s)
  else
    let b := octet w s.pos
    if b = 13 then (.more, { s with firstCr := s.pos - s.line, phase := .cr, pos := s.pos + 1 })
    else if b = 10 then (.bareLF, s)
    else (.more, { s with pos := s.pos + 1, phase := .control, dirty := true })

/-- `Scanner::close`: the line from `s.line` ends with the CRLF whose LF is
at `lf`. `lines` is the size of the row table. -/
def close (B : LB) (w : Bytes) (lines : Nat) (s : MS) (lf : Nat) : Out × MS :=
  let e := lf - 1
  let next := lf + 1
  let empty := e == s.line
  let row : MRow := ⟨s.line % 4294967296, e % 4294967296, !s.dirty && !s.bare, s.bare⟩
  let len := if s.bare then s.firstCr else e - s.line
  let first := octet w s.line
  if s.started && !empty && lineOver B s len first then (.tooLarge, s)
  else
    let line := s.line
    let s0 := { s with line := next, pos := next, phase := .plain, dirty := false, bare := false }
    if !s.started then
      if empty && s0.empties < B.empties then
        (.more, { s0 with empties := s0.empties + 1, sect := next, wordsAt := next })
      else
        let s1 := if B.words then words w e s0 else s0
        let cr := if row.bareCr then some (line + s0.firstCr) else none
        let flaw := if B.words then startFlaw B w s1 line e cr else none
        match flaw with
        | some f => (.start f, s1)
        | none =>
          (.more, { s1 with start := row, started := true,
                            sect := if B.whole then s1.sect else next })
    else if empty then
      if B.whole then (.done next, s0)
      else
        let size := if B.countsEnd then next else line
        if size - s0.sect > B.maxSection then (.doneOver next, s0) else (.done next, s0)
    else
      let s1 := if !row.bareCr && first != 32 && first != 9 then { s0 with proper := true }
        else s0
      if s1.rows.length ≥ lines then (.tooLarge, s1)
      else (.more, { s1 with rows := s1.rows ++ [row] })

/-- `Scanner::advance`. -/
def advance (B : LB) (w : Bytes) (lines : Nat) (s : MS) (e : Nat) : Out × MS :=
  let rest := range w s.pos e
  match s.phase with
  | .plain =>
    let a := s.pos + lead fieldByte rest
    let s := { s with pos := a }
    if a + 1 < e ∧ octet w a = 13 ∧ octet w (a + 1) = 10 then close B w lines s (a + 1)
    else stop w s e
  | .control =>
    stop w { s with pos := s.pos + lead (fun x => x != bCR && x != bLF) rest } e
  | .cr =>
    let byte := octet rest 0
    if byte = 10 then close B w lines s s.pos
    else if byte = 13 then (.more, { s with bare := true, pos := s.pos + 1 })
    else if byte ≠ 256 then (.more, { s with bare := true, phase := .bare })
    else (.more, s)
  | .bare =>
    let a := s.pos + lead (· != bLF) rest
    let s := { s with pos := a }
    if a ≥ e then (.more, if octet w (a - 1) = 13 then { s with phase := .cr } else s)
    else if octet w (a - 1) = 13 then close B w lines s a
    else (.bareLF, s)

/-- `Scanner::judge`. -/
def judge (B : LB) (w : Bytes) (s : MS) (e : Nat) : Out × MS :=
  if !s.started && B.words then
    let upto := s.line + startLength s
    let s := words w upto s
    (match startFlaw B w s s.line upto (crAt s) with
      | some f => .start f
      | none => .more, s)
  else if !s.started then (if sectionOver B s e then .tooLarge else .more, s)
  else if sectionOver B s e then (.tooLarge, s)
  else if lineOver B s (length s) (octet w s.line) then (.tooLarge, s)
  else (.more, s)

/-- The loop of `Scanner::lines`, with fuel. -/
def loop (B : LB) (w : Bytes) (lines : Nat) : Nat → MS → Out × MS
  | 0, s => (.more, s)
  | fuel + 1, s =>
    let e := window B w s
    if s.pos ≥ e then judge B w s e
    else
      match advance B w lines s e with
      | (.more, s') => loop B w lines fuel s'
      | r => r

/-- `Scanner::lines`. -/
def linesF (B : LB) (w : Bytes) (lines fuel : Nat) (s : MS) : Out × MS :=
  match loop B w lines fuel s with
  | (.bareLF, s) =>
    let e := s.pos + 1
    if !s.started && B.words then
      let s := words w s.pos s
      match startFlaw B w s s.line s.pos (crAt s) with
      | some f => (.start f, s)
      | none => (.bareLF, s)
    else if s.started && !B.lfFirst then
      if sectionOver B s e then (.bareLFOver, s)
      else if lineOver B s (length s) (octet w s.line) then (.bareLFOver, s)
      else (.bareLF, s)
    else (.bareLF, s)
  | r => r

/-- `Scanner::quiet`. -/
def quiet (B : LB) (s : MS) : Nat :=
  let sect := s.sect + B.maxSection
  if s.started then min (s.line + B.maxLine) sect
  else if !B.words then sect
  else if s.spaces = 0 then s.line + B.maxMethod
  else if s.spaces = 1 then s.firstSp + B.maxTarget + 1
  else s.secondSp + 9

/-- `Scanner::scan`. -/
def scan (B : LB) (w : Bytes) (lines fuel : Nat) (s : MS) : Out × MS :=
  if s.phase = .plain ∧ w.length ≤ quiet B s then
    let r := if s.started || !B.words then lead fieldByte (w.drop s.pos)
      else lead wordByte (w.drop s.pos)
    let s := { s with pos := s.pos + r }
    if s.pos ≥ w.length then (.more, s) else linesF B w lines fuel s
  else linesF B w lines fuel s

end Http1BridgeLinesModel
