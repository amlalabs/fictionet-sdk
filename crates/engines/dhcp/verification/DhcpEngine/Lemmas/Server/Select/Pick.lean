import DhcpEngine.Lemmas.Server.CfgOk
import DhcpEngine.Lemmas.Server.Lib

/-! # What a pick holds (`select::Pick`)

`pickBytes`: the octets a pick holds, none for `Nothing`; `firstPick`: the
pick of the first row of a table that passes a test; `PickOk`: a pick whose
octets can be read. `stored_slice` and `default_slice` read a stored value
and a default's octets as the code slices them. Nothing here names a
translated function of the server. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerReplyCfg

set_option autoImplicit false

namespace DhcpServerPicks

/-- The octets of a span. -/
def spanList (values : List U8) (sp : server.config.Span) : List U8 :=
  (values.drop sp.start.val).take sp.length.val

/-- The value a pick holds, none for `Nothing`. -/
def pickBytes (c : server.config.Config) (binding : server.Params) :
    server.select.Pick → Option (List U8)
  | .Nothing => none
  | .Configured sp => some (spanList c.values.val sp)
  | .Stored start len => some ((binding.octets.val.drop start.val).take len.val)
  | .Default len bytes => some (bytes.val.take len.val)

/-- The pick of the first row of `l` meeting `p`. -/
def firstPick {α : Type} (l : List α) (p : α → Bool) (v : α → server.config.Span) :
    server.select.Pick :=
  match l.find? p with
  | some r => .Configured (v r)
  | none => .Nothing

theorem firstPick_cons {α : Type} (a : α) (l : List α) (p : α → Bool) (v : α → server.config.Span) :
    firstPick (a :: l) p v = if p a then .Configured (v a) else firstPick l p v := by
  simp only [firstPick, List.find?_cons]
  cases p a <;> simp

theorem firstPick_nil {α : Type} (p : α → Bool) (v : α → server.config.Span) :
    firstPick [] p v = .Nothing := rfl

end DhcpServerPicks

namespace DhcpServerChoice

/-- The picks whose value can be read: a configured span inside `values`,
a stored value inside the binding's 308 octets, a default of at most four
octets. -/
def PickOk (c : server.config.Config) : server.select.Pick → Prop
  | .Nothing => True
  | .Configured sp => SpanIn c.values sp
  | .Stored st ln => st.val + ln.val ≤ 308
  | .Default ln _ => ln.val ≤ 4

end DhcpServerChoice

namespace DhcpServerEffect

/-- A stored value's octets, `start` to `start + length` of the binding's
octets, as the code slices them. -/
theorem stored_slice (o : Array U8 308#usize) (st ln : Usize) (h : st.val + ln.val ≤ 308) :
    ∃ i s, st + ln = ok i ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) o { start := st, «end» := i } = ok s ∧
      s.val = (o.val.drop st.val).take ln.val := by
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := st) (y := ln) (by scalar_tac))
  obtain ⟨s, hs, hsv⟩ := ok_of_spec
    (Array.index_SliceIndexRangeUsizeSlice.step o { start := st, «end» := i }
      (by change st.val ≤ i.val; omega) (by change i.val ≤ (308#usize).val; simp; omega))
  refine ⟨i, s, hi, hs, ?_⟩
  rw [hsv.1]
  simp only [List.slice, hiv]
  congr 1
  omega

/-- A default's first `length` octets, as the code slices them. -/
theorem default_slice (b : Array U8 4#usize) (ln : Usize) (h : ln.val ≤ 4) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) b { «end» := ln } = ok s ∧
      s.val = b.val.take ln.val := by
  simp only [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨s, hs, hsv⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := ln } b.to_slice
      (by change ln.val ≤ b.to_slice.val.length; simp; omega))
  refine ⟨s, hs, ?_⟩
  rw [hsv.1]
  simp [List.slice, Array.to_slice]

end DhcpServerEffect
