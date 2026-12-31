import Http1Engine.Effect.Core.Result
import Http1BridgeLinesStep

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok ok_eq_ok)
open Http1Bridge http1.lines

set_option autoImplicit false

namespace Http1EnginePorts.Offer

variable {H L : Usize} {bd : Bounds} {s t : Scanner} {rs rt : Rows L} {f : Found}

/-- Endpoints between successive lines leave at least one byte for each
separator. The scanner clears the old value span when it stores a line. -/
structure Raw (rows : List Row) (n limit : Nat) : Prop where
  len : n ≤ rows.length
  size : n ≤ limit
  placed : ∃ pos : Nat → Nat, pos n ≤ limit ∧
    ∀ i, i < n → ∃ row, rows[i]? = some row ∧ pos i ≤ row.start.val ∧
      row.start.val ≤ row.end.val ∧ row.end.val + 1 ≤ pos (i+1) ∧ row.value_end.val = 0

theorem Raw.empty (rows : List Row) (limit : Nat) : Raw rows 0 limit :=
  { len := Nat.zero_le _, size := Nat.zero_le _, placed := ⟨fun _ => 0, Nat.zero_le _, by simp⟩ }

theorem Raw.more {rows : List Row} {n lo hi : Nat} (raw : Raw rows n lo)
    (le : lo ≤ hi) : Raw rows n hi := by
  obtain ⟨pos, endPos, lines⟩ := raw.placed
  exact { len := raw.len, size := raw.size.trans le, placed := ⟨pos, endPos.trans le, lines⟩ }

theorem Raw.store {rows : List Row} {n lo hi : Nat} {row : Row}
    (raw : Raw rows n lo) (start : row.start.val = lo)
    (order : lo ≤ row.end.val) (stop : row.end.val < hi) (empty : row.value_end.val = 0) :
    Raw (Http1BridgeLines.putList rows n row) (n+1) hi := by
  obtain ⟨pos, endPos, lines⟩ := raw.placed
  have := raw.size
  refine { len := Http1BridgeLines.putList_inside .., size := by omega,
           placed := ⟨fun i => if i ≤ n then pos i else hi, by simp, ?_⟩ }
  intro i inside
  by_cases last : i = n
  · subst i
    exact ⟨row, Http1BridgeLines.putList_last ..,
      by simpa [start, order, empty] using ⟨endPos, stop⟩⟩
  obtain ⟨r, atRow, fits⟩ := lines i (by omega)
  exact ⟨r, Http1BridgeLines.putList_kept (by omega) atRow,
    by simpa [show i ≤ n by omega, show i+1 ≤ n by omega]⟩

/-- Head capacity includes the ignored empty line, start line and lookahead. -/
structure Limits (H : Usize) (bd : Bounds) : Prop where
  fits : bd.max_method.val + bd.max_target.val + bd.max_section.val + 19 ≤ H.val
  narrow : H.val ≤ 4294967295
  skip : bd.empties.val = 1
  words : bd.words = true
  whole : bd.whole = false
  counts : bd.counts_end = true

structure Scan (H : Usize) (bd : Bounds) (s : Scanner) (rs : Rows L) : Prop where
  raw : Raw rs.list.val s.count.val s.line.val
  cap : s.line.val ≤ H.val
  cursor : s.line.val ≤ s.at.val
  cr : s.phase = .Cr ∨ s.phase = .Bare → s.line.val < s.at.val
  first : s.started = false → s.line.val ≤ 2 * s.empties.val ∧ s.empties.val ≤ 1
  base : s.started = true → s.section.val ≤ bd.max_method.val + bd.max_target.val + 15

def After (H : Usize) (bd : Bounds) (f : Found) (s : Scanner) (rs : Rows L) : Prop :=
  Raw rs.list.val s.count.val H.val ∧ (f = .More → Scan H bd s rs)

theorem Scan.after (h : Scan H bd s rs) : After H bd f s rs :=
  ⟨h.raw.more h.cap, fun _ => h⟩

theorem Scan.move {i : Usize} {phase : Phase} (h : Scan H bd s rs)
    (le : s.at.val ≤ i.val) (strict : phase = .Cr ∨ phase = .Bare → s.line.val < i.val) :
    Scan H bd { s with «at» := i, phase := phase } rs :=
  { raw := h.raw, cap := h.cap, cursor := h.cursor.trans le, cr := strict,
    first := h.first, base := h.base }

theorem Scan.run {i : Usize} (h : Scan H bd s rs) (le : s.at.val ≤ i.val) :
    Scan H bd { s with «at» := i } rs :=
  h.move le fun p => lt_of_lt_of_le (h.cr p) le

end Http1EnginePorts.Offer
