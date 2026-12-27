import Http1BridgeLinesModel

/-! # The lines of a section: the model computes the reference

The invariant of the proof that `scan` of `Http1BridgeLinesModel`, from
`MS.new` and on the section's first octets given whole or in any pieces,
finds what `ref` of `Http1BridgeLinesFacts` says (the same verdict,
start-line and field lines): `Ready`, and its start (`ready_new`). The proof
is `scan_ref` (`Http1BridgeLinesRefScan`); `Http1BridgeLinesScan` lifts it to
the translated scanner. Imports no translation.

The scanner's state after the octets `q` it looked at is described by `Abs`:
the lines of `q`, the unfinished line, and what the scanner keeps of them.
Between turns of its loop the scanner may have read past a prefix that
settles the section, in two ways only (`Pending`): a request-line flaw it
judges when the line ends or its window does (`flaw_append` keeps the flaw),
and the section's limit passed by the octet just read, which the next turn
judges. -/

namespace Http1BridgeLinesModel

open Http1Spec Http1BridgeLinesFacts
open Http1Bridge (fieldByte)

set_option autoImplicit false

/-- A row for the line `l` that starts at `o`, as the scanner writes it
(`as u32` on the offsets). -/
def rowM (o : Nat) (l : Bytes) : MRow :=
  ⟨o % 4294967296, (o + l.length) % 4294967296, l.all fieldByte, l.contains bCR⟩

/-- The octets of a line before its first CR. -/
def beforeCr (t : Bytes) : Bytes := t.takeWhile (· != bCR)

/-- The phase and the line's flags say what the unfinished line `t` holds. -/
def PhaseOk (t : Bytes) (s : MS) : Prop :=
  match s.phase with
  | .plain => t.all fieldByte = true ∧ s.dirty = false ∧ s.bare = false
  | .control => bCR ∉ t ∧ t.all fieldByte = false ∧ s.dirty = true ∧ s.bare = false
  | .cr => t.getLast? = some bCR ∧ s.firstCr = (beforeCr t).length ∧
      s.dirty = !(beforeCr t).all fieldByte ∧ s.bare = t.dropLast.contains bCR
  | .bare => s.bare = true ∧ bCR ∈ t ∧ s.firstCr = (beforeCr t).length ∧
      s.dirty = !(beforeCr t).all fieldByte

/-- Where the SP of `u` are, counted from `base`. -/
def sps (u : Bytes) (base : Nat) : List Nat :=
  (u.zipIdx.filter (fun p => p.1 == bSP)).map (fun p => base + p.2)

/-- While a request-line is read: the first two SP among its octets up to
`wordsAt`. -/
def WordsOk (B : LB) (q : Bytes) (ls : List Bytes) (s : MS) : Prop :=
  started B ls = false → B.words = true →
    let p := sps (range q s.line s.wordsAt) s.line
    s.line ≤ s.wordsAt ∧ s.wordsAt ≤ s.line + startLength s ∧ s.spaces = min 2 p.length ∧
      (1 ≤ s.spaces → s.firstSp = p.getD 0 0) ∧ (s.spaces = 2 → s.secondSp = p.getD 1 0)

/-- The scanner, having looked at the octets `q`, keeps what they say. -/
def Abs (B : LB) (q : Bytes) (s : MS) : Prop :=
  ∃ ls t, split q = some (ls, t) ∧ s.pos = q.length ∧ s.line = q.length - t.length ∧
    PhaseOk t s ∧ s.empties = skipped B ls ∧ s.started = started B ls ∧ s.sect = sec B ls ∧
    s.proper = proper B ls ∧
    s.start = (if B.startLine && started B ls then
      rowM (off ls (skipped B ls)) (ls.getD (skipped B ls) []) else MRow.empty) ∧
    s.rows = (placed B ls).2.map (fun p => rowM p.1 p.2) ∧
    WordsOk B q ls s

/-- What may already settle the octets `q` while the loop goes on: nothing;
a request-line flaw; or the section's limit, passed at the last octet. -/
def Pending (B : LB) (q : Bytes) (s : MS) : Prop :=
  NoDec B q q.length ∨
    (s.started = false ∧ B.words = true ∧ ∃ k f, first B q = some (k, .start f)) ∨
    ((s.started = true ∨ B.whole = true) ∧ s.sect + B.maxSection + 1 ≤ q.length ∧
      first B q = some (q.length, .tooLarge))

/-- Between scans: no SP of an unfinished request-line was passed unsearched
(the fast path of `scan` stops at SP, so `quiet` is right). -/
def Fresh (B : LB) (q : Bytes) (s : MS) : Prop :=
  s.started = false → B.words = true → s.spaces < 2 → bSP ∉ q.drop s.wordsAt

/-- A scanner ready for more octets after `q`: it looked at all of them and
nothing settles the section yet. Between scans it is not in the bare-CR phase
right after a CR (the loop leaves that phase at the next octet), it found at
most two SP, it searched no SP of a start-line it does not judge by its
words, and the field lines it found take three octets each at least. -/
def Ready (B : LB) (q : Bytes) (s : MS) : Prop :=
  Abs B q s ∧ NoDec B q q.length ∧ Fresh B q s ∧
    (s.phase = .bare → q.getLast? ≠ some bCR) ∧ s.spaces ≤ 2 ∧
    (s.started = false → B.words = false → s.wordsAt = s.line) ∧
    3 * s.rows.length + s.sect ≤ s.line

/-- What the model found, in the reference's terms. -/
def foundOf (B : LB) (r : Out × MS) : Out × Option MRow × List MRow :=
  (r.1, (if B.startLine && r.2.started then some r.2.start else none), r.2.rows)

/-- What the reference finds, with the rows the scanner would write. -/
def refRows (B : LB) (w : Bytes) : Out × Option MRow × List MRow :=
  let R := ref B w
  (R.out, R.start.map (fun p => rowM p.1 p.2), R.fields.map (fun p => rowM p.1 p.2))

theorem ready_new (B : LB) : Ready B [] (MS.new B.startLine) := by
  refine ⟨⟨[], [], rfl, rfl, rfl, ?_⟩, noDec_zero B [], ?_⟩
  · cases h : B.startLine <;>
      simp [PhaseOk, MS.new, skipped, started, sec, fieldStart, off, proper, fieldLines,
        placed, WordsOk, sps, range, startLength, h]
  · refine ⟨fun _ _ _ => by simp [MS.new], fun h => by simp [MS.new] at h, by simp [MS.new],
      fun _ _ => rfl, by simp [MS.new]⟩

#print axioms ready_new

end Http1BridgeLinesModel
