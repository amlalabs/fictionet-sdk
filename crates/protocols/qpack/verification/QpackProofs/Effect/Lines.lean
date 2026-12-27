module

public import QpackProofs.Effect.Fill
public import QpackProofs.Effect.Prefix
public import QpackProofs.Lemmas.Budget
import all FictionetProtoQpack.Groups.decoder_Lines_clear
import all FictionetProtoQpack.Groups.decoder_Lines_new
import all FictionetProtoQpack.Groups.decoder_Scope
import all FictionetProtoQpack.Groups.decoder_lines_layout

@[expose] public section

set_option autoImplicit false

/-! # The decoded lines' arena

`decoder::Lines` keeps the decoded field lines of a section: their octets,
name then value, one after another in `octets`, and a row per line. Its
budget bounds the lines' size, each line's octets plus 32 (RFC 9114 section
4.2.2). `LinesHolds o ls`: the arena holds the lines `ls`, in order.
`put_spec`: appending a line either fits the budget and holds one more line,
or does not and changes nothing. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

variable {O R S H LO LL : Type} [so : HpackRefines.Store O U8]
  [sr : HpackRefines.Store R fictionet_proto_hpack.table.Row] [ss : HpackRefines.Store S U8]
  [sh : HpackRefines.Store H decoder.Held] [lo : HpackRefines.Store LO U8]
  [ll : HpackRefines.Store LL decoder.Line]

/-- The arena's storage, allocated once. -/
def Storage (o : decoder.Lines LO LL) : Prop :=
  (lo.view o.octets).length = o.budget.val ∧ (ll.view o.rows).length = o.budget.val / 32

/-- One row in the lines arena matches a decoded field line. -/
structure LineRowHolds (o : decoder.Lines LO LL) (i : Nat) (line : Qpack.FieldLine) where
  row : decoder.Line
  atIndex : (ll.view o.rows).val[i]? = some row
  inUsed : row.start.val + row.name.val + row.value.val ≤ o.used.val
  nameLen : row.name.val = line.name.length
  valueLen : row.value.val = line.value.length
  never : row.never = line.neverIndex
  octets : octs (((lo.view o.octets).val.drop row.start.val).take (row.name.val + row.value.val)) =
    line.name ++ line.value

/-- The arena holds the field lines `ls`, in order. -/
structure LinesHolds (o : decoder.Lines LO LL) (ls : List Qpack.FieldLine) : Prop where
  storage : Storage o
  count : o.count.val = ls.length
  used : o.used.val + 32 * ls.length = o.charged.val
  charged : o.charged.val = linesSize ls
  fits : o.charged.val ≤ o.budget.val
  rows : ∀ (i : Nat) (line : Qpack.FieldLine), ls[i]? = some line → Nonempty (LineRowHolds o i line)

theorem linesSize_append (ls : List Qpack.FieldLine) (l : Qpack.FieldLine) :
    linesSize (ls ++ [l]) = linesSize ls + lineSize l := by
  simp [linesSize]

theorem linesSize_ge (ls : List Qpack.FieldLine) : 32 * ls.length ≤ linesSize ls := by
  induction ls with
  | nil => simp [linesSize]
  | cons l ls ih =>
    rw [linesSize_cons]
    simp only [List.length_cons, lineSize]
    omega

/-- `Lines::new` on octets and rows of the length `lines_layout` gives for
them: an arena whose budget is the octets' length. -/
theorem lines_new_spec (octets : LO) (rows : LL)
    (hrows : (ll.view rows).length = (lo.view octets).length / 32) :
    ∃ o, decoder.Lines.new lo.r lo.m ll.r ll.m octets rows = ok (some o) ∧ Storage o ∧
      o.budget.val = (lo.view octets).length := by
  unfold decoder.Lines.new decoder.lines_layout
  simp only [lo.as_ref, ll.as_ref, bind_ok]
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (Slice.len (lo.view octets))
    (y := decoder.OVERHEAD) (by rw [overhead_val]; decide))
  simp only [hq, bind_ok]
  have hsame : ¬ (Slice.len (ll.view rows) != q) = true := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not]
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, hrows, hqv, Slice.len_val, overhead_val]
  simp only [hsame, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ⟨?_, ?_⟩, Slice.len_val _⟩
  · show (lo.view octets).length = (Slice.len (lo.view octets)).val
    rw [Slice.len_val]
  · show (ll.view rows).length = (Slice.len (lo.view octets)).val / 32
    rw [Slice.len_val, hrows]

/-- Outcome of clearing a lines arena. -/
structure ClearResult (o : decoder.Lines LO LL) where
  out : decoder.Lines LO LL
  eq : decoder.Lines.clear lo.r lo.m ll.r ll.m o = ok out
  holds : LinesHolds out []
  budget : out.budget = o.budget
  octets : lo.view out.octets = lo.view o.octets
  rows : ll.view out.rows = ll.view o.rows

theorem clear_spec (o : decoder.Lines LO LL) (h : Storage o) :
    Nonempty (ClearResult o) := by
  refine ⟨{ out := _, eq := rfl, holds := ?_, budget := rfl, octets := rfl, rows := rfl }⟩
  exact {
    storage := h, count := rfl, used := rfl, charged := rfl, fits := by simp,
    rows := by simp }

theorem setSlice_eq {α : Type} (s s' : List α) (i : Nat) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  simp only [List.setSlice!]
  have : min s'.length (s.length - i) = s'.length := by omega
  rw [this, List.take_of_length_le (Nat.le_refl _)]

theorem setSlice_app {α : Type} (X Y b : List α) (h : b.length ≤ Y.length) :
    (X ++ Y).setSlice! X.length b = X ++ b ++ Y.drop b.length := by
  rw [setSlice_eq _ _ _ (by simp; omega)]
  simp [List.drop_append]

theorem write_two {α : Type} (o a b : List α) (u : Nat)
    (h : u + a.length + b.length ≤ o.length) :
    (o.setSlice! u a).setSlice! (u + a.length) b =
      o.take u ++ a ++ b ++ o.drop (u + a.length + b.length) := by
  rw [setSlice_eq o a u (by omega)]
  have hX : (o.take u ++ a).length = u + a.length := by simp; omega
  rw [← hX, setSlice_app _ _ _ (by simp; omega), hX, List.drop_drop]

/-- The octets of a range before `u` are not touched by writes from `u`. -/
theorem read_before {α : Type} (o rest : List α) (u start len : Nat) (hu : u ≤ o.length)
    (h : start + len ≤ u) :
    ((o.take u ++ rest).drop start).take len = (o.drop start).take len := by
  rw [List.drop_append_of_le_length (by simp; omega)]
  rw [List.take_append_of_le_length (by simp; omega)]
  rw [List.drop_take, List.take_take]
  congr 1
  omega

theorem read_written {α : Type} (o a b rest : List α) (u : Nat) (hu : u ≤ o.length) :
    ((o.take u ++ a ++ b ++ rest).drop u).take (a.length + b.length) = a ++ b := by
  have : (o.take u).length = u := by simp; omega
  rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by omega)]
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append, ← List.append_assoc]
  rw [List.take_append_of_le_length (by simp)]
  simp

/-- Appending a line: within the budget, the arena holds one more line;
past it, `TooLarge` and the arena unchanged. -/
theorem put_spec (o : decoder.Lines LO LL) (ls : List Qpack.FieldLine) (h : LinesHolds o ls)
    (pair : decoder.Pair) (never : Bool) (wire : Slice U8) (t : fictionet_proto_hpack.table.Table O R)
    (sn sv : List UInt8) (hn : PieceHolds wire.val t pair.name sn)
    (hv : PieceHolds wire.val t pair.value sv) :
    ∃ r o', decoder.Lines.put lo.r lo.m ll.r ll.m so.r so.m sr.r sr.m o pair never wire t = ok (r, o') ∧
      match r with
      | .Ok () => linesSize ls + lineSize ⟨sn, sv, never⟩ ≤ o.budget.val ∧
          LinesHolds o' (ls ++ [⟨sn, sv, never⟩]) ∧ o'.budget = o.budget
      | .Err e => e = .TooLarge ∧ o.budget.val < linesSize ls + lineSize ⟨sn, sv, never⟩ ∧ o' = o := by
  obtain ⟨n, hn1, hn2⟩ := piece_length_spec hn
  obtain ⟨v, hv1, hv2⟩ := piece_length_spec hv
  have hst := h.storage
  have hfit := h.fits
  have hge := linesSize_ge ls
  have hch := h.charged
  have hus := h.used
  have overhead : decoder.OVERHEAD.val = 32 := overhead_val
  unfold decoder.Lines.put
  simp only [hn1, hv1, bind_ok]
  obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (Usize.sub_spec (x := o.budget) (y := o.charged)
    (by scalar_tac))
  simp only [hroom, bind_ok]
  have size : lineSize ⟨sn, sv, never⟩ = n.val + v.val + 32 := by
    simp [lineSize, hn2, hv2]
  by_cases h1 : room < decoder.OVERHEAD
  · simp only [h1, ↓reduceIte]
    exists .Err .TooLarge, o
    refine ⟨rfl, rfl, ?_, rfl⟩
    have := (UScalar.lt_equiv _ _).mp h1
    omega
  · simp only [h1, ↓reduceIte]
    have h1' : ¬ room.val < 32 := fun x => h1 ((UScalar.lt_equiv _ _).mpr (by omega))
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := room) (y := decoder.OVERHEAD)
      (by scalar_tac))
    simp only [hi, bind_ok]
    by_cases h2 : n > i
    · simp only [h2, ↓reduceIte]
      exists .Err .TooLarge, o
      refine ⟨rfl, rfl, ?_, rfl⟩
      have := (UScalar.lt_equiv _ _).mp h2
      omega
    · simp only [h2, ↓reduceIte]
      have h2' : n.val ≤ i.val := by
        have : ¬ i.val < n.val := fun x => h2 ((UScalar.lt_equiv _ _).mpr x)
        omega
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.sub_spec (x := i) (y := n) (by scalar_tac))
      simp only [hi1, bind_ok]
      by_cases h3 : v > i1
      · simp only [h3, ↓reduceIte]
        exists .Err .TooLarge, o
        refine ⟨rfl, rfl, ?_, rfl⟩
        have := (UScalar.lt_equiv _ _).mp h3
        omega
      · simp only [h3, ↓reduceIte]
        have h3' : v.val ≤ i1.val := by
          have : ¬ i1.val < v.val := fun x => h3 ((UScalar.lt_equiv _ _).mpr x)
          omega
        have within : linesSize ls + lineSize ⟨sn, sv, never⟩ ≤ o.budget.val := by omega
        have hcount : ¬ o.count ≥ Slice.len (ll.view o.rows) := by
          intro x
          have := (UScalar.le_equiv _ _).mp x
          rw [Slice.len_val, hst.2, h.count] at this
          have : 32 * (ls.length + 1) ≤ o.budget.val := by omega
          omega
        simp only [ll.as_ref, bind_ok, hcount, ↓reduceIte]
        obtain ⟨middle, hm, hmv⟩ := ok_of_spec (Usize.add_spec (x := o.used) (y := n)
          (by scalar_tac))
        simp only [hm, bind_ok]
        obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := middle) (y := v)
          (by scalar_tac))
        simp only [he, bind_ok]
        have hend : e.val ≤ (lo.view o.octets).length := by rw [hst.1]; omega
        obtain ⟨mback, hmo, hmback⟩ := lo.as_mut o.octets
        simp only [hmo, bind_ok, uncurry_apply_pair]
        obtain ⟨⟨s, back⟩, hs, hrest_s⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
            { start := o.used, «end» := middle } (lo.view o.octets) (by scalar_tac) (by scalar_tac))
        have hsl := hrest_s.2.1
        have hback := hrest_s.2.2
        simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs, bind_ok]
        obtain ⟨s1, hs1, hs1v⟩ := fill_spec pair.name wire t s sn hn (by
          simp at hsl; scalar_tac)
        simp only [uncurry_apply_pair, hs1, bind_ok]
        have hlen1 : (back s1).length = (lo.view o.octets).length := by
          simp only [Slice.length, hback]; simp
        have hview1 : lo.view (mback (back s1)) = back s1 := hmback _ hlen1
        obtain ⟨mback1, hmo1, hmback1⟩ := lo.as_mut (mback (back s1))
        rw [hview1] at hmo1 hmback1
        simp only [hmo1, bind_ok, uncurry_apply_pair]
        obtain ⟨⟨s2, back1⟩, hs2, hrest_s2⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
            { start := middle, «end» := e } (back s1) (by scalar_tac) (by rw [hlen1]; scalar_tac))
        have hs2l := hrest_s2.2.1
        have hback1 := hrest_s2.2.2
        simp only [hs2, bind_ok, uncurry_apply_pair]
        obtain ⟨s3, hs3, hs3v⟩ := fill_spec pair.value wire t s2 sv hv (by
          simp at hs2l; scalar_tac)
        simp only [hs3, bind_ok]
        have hlt : o.count.val < (ll.view o.rows).length := by
          have : ¬ Slice.len (ll.view o.rows) ≤ o.count := hcount
          have := (UScalar.le_equiv _ _).not.mp this
          rw [Slice.len_val] at this; omega
        obtain ⟨rback, hmr, hrback⟩ := ll.as_mut o.rows
        simp only [hmr, bind_ok, uncurry_apply_pair]
        obtain ⟨s9, hs9, hs9v⟩ := ok_of_spec (Slice.update_spec (ll.view o.rows) o.count
          (decoder.Line.mk o.used n v never) hlt)
        simp only [hs9, bind_ok]
        obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := o.count) (y := 1#usize)
          (by scalar_tac))
        simp only [hc1, bind_ok]
        obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.add_spec (x := n) (y := v) (by scalar_tac))
        simp only [hi4, bind_ok]
        obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := i4) (y := decoder.OVERHEAD)
          (by scalar_tac))
        simp only [hi5, bind_ok]
        obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Usize.add_spec (x := o.charged) (y := i5)
          (by scalar_tac))
        simp only [hi6, bind_ok]
        refine ⟨.Ok (), _, rfl, ?_⟩
        refine ⟨within, ?_, rfl⟩
        have hs1l : s1.val.length = n.val := by
          have := congrArg List.length hs1v; simp [octs] at this; omega
        have hs3l : s3.val.length = v.val := by
          have := congrArg List.length hs3v; simp [octs] at this; omega
        have hlen3 : (back1 s3).length = (back s1).length := by
          simp only [Slice.length, hback1]; simp
        have hoct : (lo.view (mback1 (back1 s3))).val = (lo.view o.octets).val.take o.used.val ++
            s1.val ++ s3.val ++
            (lo.view o.octets).val.drop (o.used.val + s1.val.length + s3.val.length) := by
          rw [hmback1 _ hlen3, hback1, hback]
          have := write_two (lo.view o.octets).val s1.val s3.val o.used.val (by
            rw [hs1l, hs3l]; have := hend; simp only [Slice.length] at this; omega)
          rw [← this, hs1l]
          simp only [hmv, Slice.setSlice!_val]
        have hrows : (ll.view (rback s9)).val = (ll.view o.rows).val.set o.count.val
            (decoder.Line.mk o.used n v never) := by
          rw [hrback _ (by rw [hs9v]; simp), hs9v]
          simp
        have hu : o.used.val ≤ (lo.view o.octets).val.length := by
          have := hend; simp only [Slice.length] at this; omega
        have hct := h.count
        refine {
          storage := ⟨?_, ?_⟩, count := ?_, used := ?_, charged := ?_, fits := ?_,
          rows := ?_ }
        · show (lo.view (mback1 (back1 s3))).val.length = _
          rw [hoct]
          have := hend; simp only [Slice.length] at this
          simp; rw [hs1l, hs3l]; rw [← hst.1]; simp only [Slice.length]; omega
        · show (ll.view (rback s9)).val.length = _
          rw [hrows, List.length_set]
          exact hst.2
        · simp only [List.length_append, List.length_singleton]; rw [hc1v, hct]; rfl
        · simp only [List.length_append, List.length_singleton]
          have := hus; omega
        · rw [hi6v, hi5v, hi4v, overhead, linesSize_append, size, hch]
        · have hw := within; rw [size, ← hch] at hw; show i6.val ≤ o.budget.val; omega
        · intro i line hi
          rcases Nat.lt_or_ge i ls.length with hlt2 | hge2
          · rw [List.getElem?_append_left hlt2] at hi
            obtain ⟨hr⟩ := h.rows i line hi
            refine ⟨{
              row := hr.row, atIndex := ?_, inUsed := by show _ ≤ e.val; have := hr.inUsed; omega,
              nameLen := hr.nameLen, valueLen := hr.valueLen, never := hr.never, octets := ?_ }⟩
            · show (ll.view (rback s9)).val[i]? = some hr.row
              rw [hrows, List.getElem?_set_ne (by omega)]
              exact hr.atIndex
            · dsimp only; rw [hoct, ← hr.octets]; simp only [List.append_assoc]
              have := hr.inUsed
              rw [read_before _ _ _ _ _ hu (by omega)]
          · have hi' : i = ls.length := by
              obtain ⟨this, -⟩ := List.getElem?_eq_some_iff.mp hi
              simp at this; omega
            subst hi'
            rw [List.getElem?_append_right (Nat.le_refl _)] at hi
            simp at hi; subst hi
            refine ⟨{
              row := decoder.Line.mk o.used n v never, atIndex := ?_, inUsed := ?_,
              nameLen := hn2, valueLen := hv2, never := rfl, octets := ?_ }⟩
            · show (ll.view (rback s9)).val[ls.length]? = some _
              rw [hrows, ← hct, List.getElem?_set_self hlt]
            · show o.used.val + n.val + v.val ≤ e.val; omega
            · simp only
              rw [hoct, ← hs1l, ← hs3l, read_written _ _ _ _ _ hu]
              simp [octs, ← hs1v, ← hs3v]

end QpackRefines
