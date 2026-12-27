import Http1BridgeLinesModel

/-! # Bridge: `lines.rs`, the translation computes the model

The relation for the proof that every translated method of `Scanner` returns `ok` with, as its
result, the function of the same name in `Http1BridgeLinesModel` on the spec octets of
the slice, with the scanner and its row table read as the model's state
(`Rel`, `WF`), and its start (`new_rel`, `new_wf`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1BridgeLinesFacts Http1BridgeLinesModel
open Http1Bridge (sb)

namespace Http1BridgeLines

set_option autoImplicit false

/-- The phase, as the model names it. -/
def phOf : http1.lines.Phase → Ph
  | .Plain => .plain
  | .Control => .control
  | .Cr => .cr
  | .Bare => .bare

/-- A request-line flaw, as the reference names it. -/
def flawOf : http1.lines.StartFlaw → Flaw
  | .Method => .method
  | .Target => .target
  | .Bad => .bad

/-- What a scan found, as the reference names it. -/
def outOf : http1.lines.Found → Out
  | .More => .more
  | .End n => .done n.val
  | .EndOver n => .doneOver n.val
  | .BareLf => .bareLF
  | .Start f => .start (flawOf f)
  | .TooLarge => .tooLarge
  | .BareLfOver => .bareLFOver

/-- The bounds, with whether a start-line comes first. -/
def lbOf (startLine : Bool) (b : http1.lines.Bounds) : LB :=
  ⟨startLine, b.empties.val, b.words, b.max_method.val, b.max_target.val, b.whole,
    b.max_section.val, b.counts_end, b.max_line.val, b.lf_first⟩

/-- A row as the scanner writes it: `Row::EMPTY` with the line's place and
what was seen in it; the parser's fields still zero. -/
def RowIs (r : http1.lines.Row) (m : MRow) : Prop :=
  r.start.val = m.start ∧ r.end.val = m.stop ∧ r.clean = m.clean ∧ r.bare_cr = m.bareCr ∧
    r.name_end.val = 0 ∧ r.value_start.val = 0 ∧ r.value_end.val = 0 ∧ r.next.val = 0 ∧
    r.known.val = 0

/-- The scanner and its row table stand for the model's state: every field
the same, and the first `count` rows of the table are the rows found. -/
def Rel {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L) (s : MS) :
    Prop :=
  st.at.val = s.pos ∧ st.line.val = s.line ∧ phOf st.phase = s.phase ∧ st.dirty = s.dirty ∧
    st.bare = s.bare ∧ st.first_cr.val = s.firstCr ∧ st.empties.val = s.empties ∧
    st.started = s.started ∧ st.section.val = s.sect ∧ st.proper = s.proper ∧
    st.words_at.val = s.wordsAt ∧ st.spaces.val = s.spaces ∧ st.first_sp.val = s.firstSp ∧
    st.second_sp.val = s.secondSp ∧ RowIs st.start s.start ∧
    st.count.val = s.rows.length ∧
    ∀ i (h : i < s.rows.length), ∃ hi : i < rows.val.length, RowIs (rows.val[i]'hi) (s.rows[i]'h)

/-- The model's positions as a scan keeps them between its steps: inside the
octets, the line after the field section's start, a CR where the phase says,
the start-line's SP before where they were searched to, and no more rows
than the table holds. With them no subtraction wraps and no sum passes
`usize::MAX`. -/
def WF (w : Bytes) (L : Nat) (s : MS) : Prop :=
  w.length < Usize.max ∧ s.pos ≤ w.length ∧ s.line ≤ s.pos ∧ s.sect ≤ s.line ∧
    (s.phase = .cr → s.line + s.firstCr < s.pos ∧ octet w (s.pos - 1) = 13) ∧
    (s.phase = .bare → s.line + s.firstCr < s.pos) ∧
    ((s.phase = .plain ∨ s.phase = .control) → s.bare = false) ∧
    s.spaces ≤ 2 ∧
    (s.started = false → s.line ≤ s.wordsAt ∧ s.wordsAt ≤ s.line + startLength s ∧
      (1 ≤ s.spaces → s.line ≤ s.firstSp ∧ s.firstSp < s.wordsAt ∧ octet w s.firstSp = 32) ∧
      (s.spaces = 2 → s.firstSp < s.secondSp ∧ s.secondSp < s.wordsAt ∧
        octet w s.secondSp = 32)) ∧
    s.rows.length ≤ L

/-- The fuel the model's loop is run with: each turn reads an octet or
leaves a CR's phase, and the last judges. -/
def fuel (w : Bytes) : Nat := 2 * w.length + 4

theorem row_EMPTY_eq :
    http1.lines.Row.EMPTY =
      ⟨0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, false, false, 0#u8⟩ := by
  unfold http1.lines.Row.EMPTY; rfl

theorem scanner_new_eq (startLine : Bool) :
    http1.lines.Scanner.new startLine = ok
      { «at» := 0#usize, line := 0#usize, phase := .Plain, dirty := false, bare := false,
        first_cr := 0#usize, empties := 0#usize, started := ¬ startLine, «section» := 0#usize,
        proper := false, words_at := 0#usize, spaces := 0#usize, first_sp := 0#usize,
        second_sp := 0#usize, start := http1.lines.Row.EMPTY, count := 0#usize } := rfl

theorem started_eq (st : http1.lines.Scanner) :
    http1.lines.Scanner.impl.started st = ok st.started := rfl

theorem row_spec (rows : Slice http1.lines.Row) (i : Usize) :
    http1.lines.row rows i = ok (rows.val[i.val]?.getD http1.lines.Row.EMPTY) := by
  unfold http1.lines.row
  simp only [core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
  cases rows.val[i.val]? <;> rfl

theorem set_row_spec (rows : Slice http1.lines.Row) (i : Usize) (r : http1.lines.Row) :
    ∃ out, http1.lines.set_row rows i r = ok out ∧ out.val = rows.val.set i.val r := by
  unfold http1.lines.set_row
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_ok]
  by_cases h : i.val < rows.val.length
  · have hs : rows[i]? = some (rows.val[i.val]'h) := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
    simp only [hs]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.set_opt, Slice.from_val]
    exact Http1Bridge.set_opt_some _ _ _
  · have hs : rows[i]? = none := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp only [hs]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.set_opt, Slice.from_val]
    rw [Http1Bridge.set_opt_none, List.set_eq_of_length_le (Nat.le_of_not_lt h)]

theorem new_rel {L : Usize} (rows : Array http1.lines.Row L) (startLine : Bool) :
    ∃ st, http1.lines.Scanner.new startLine = ok st ∧ Rel st rows (MS.new startLine) := by
  simp [http1.lines.Scanner.new, http1.lines.Row.EMPTY, Rel, RowIs, MS.new,
    MRow.empty, phOf]

theorem new_wf (w : Bytes) (L : Nat) (startLine : Bool) (hw : w.length < Usize.max) :
    WF w L (MS.new startLine) := by
  simp [WF, MS.new, startLength, hw]

/-- `Scanner::may_end` computes the model's `mayEnd`. The model has the
fix posted on the ledger as P2 F4 (a head counted whole does not read past
its limit); this holds once the translation is regenerated with it, and is
taken as a hypothesis until then. -/
def MayEndOk (bd : http1.lines.Bounds) (startLine : Bool) : Prop :=
  ∀ (L : Usize) (st : http1.lines.Scanner) (rows : Array http1.lines.Row L) (s : MS),
    Rel st rows s → http1.lines.Scanner.may_end st bd = ok (mayEnd (lbOf startLine bd) s)

end Http1BridgeLines

#print axioms Http1BridgeLines.new_rel
#print axioms Http1BridgeLines.new_wf
