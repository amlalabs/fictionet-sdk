module

public import QpackProofs.Effect.Integer
import all FictionetProtoQpack.Groups.decoder_STATIC_COUNT
import all FictionetProtoQpack.Groups.decoder_static_pair
import all FictionetProtoQpack.Groups.qpack_STATIC_BYTES
import all FictionetProtoQpack.Groups.qpack_STATIC_ROWS

@[expose] public section

set_option autoImplicit false

/-! # The static table

`decoder::static_pair` turns a static index into two pieces of
`STATIC_BYTES`, the name's and the value's, read from the row
`STATIC_ROWS[index]`. `static_pair_spec`: an index names a pair exactly when
it names an entry of RFC 9204 Appendix A (`Qpack.staticEntry`), and the
pieces hold that entry's name and value. The agreement of the two Rust
tables with the spec's is one check over all 99 rows (`staticAgrees`), which
the kernel evaluates once (`staticAgrees_true`). -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

/-- The octets of `STATIC_BYTES` from `start`, `length` of them. -/
def fixedOctets (start length : Nat) : List UInt8 :=
  octs ((qpack.STATIC_BYTES.val.drop start).take length)

/-- A static pair's pieces and the entry they hold. -/
structure StaticHolds (p : decoder.Pair) (e : Qpack.Entry) where
  ns : Usize
  nl : Usize
  vs : Usize
  vl : Usize
  eq : p = decoder.Pair.mk (.Fixed ns nl) (.Fixed vs vl)
  nameBound : ns.val + nl.val ≤ 2026
  valueBound : vs.val + vl.val ≤ 2026
  nameEq : fixedOctets ns.val nl.val = e.name
  valueEq : fixedOctets vs.val vl.val = e.value

/-- One row of `STATIC_ROWS` (name start, name length, value start, value
length) holds an entry: both pieces lie inside `STATIC_BYTES` and hold the
entry's octets. -/
def rowHolds (row : U16 × U16 × U16 × U16) (e : Qpack.Entry) : Bool :=
  match row with
  | (ns, nl, vs, vl) =>
    decide (ns.val + nl.val ≤ 2026) && decide (vs.val + vl.val ≤ 2026) &&
      decide (fixedOctets ns.val nl.val = e.name) &&
      decide (fixedOctets vs.val vl.val = e.value)

/-- Every row of `STATIC_ROWS` holds the spec's entry at its index. -/
def staticAgrees : Bool :=
  (List.range 99).all fun i =>
    match qpack.STATIC_ROWS.val[i]?, Qpack.staticTable[i]? with
    | some row, some e => rowHolds row e
    | _, _ => false

theorem staticAgrees_true : staticAgrees = true := by
  decide +kernel

theorem static_count_val : decoder.STATIC_COUNT.val = 99 := by
  unfold decoder.STATIC_COUNT; rfl

theorem static_pair_spec (i : U64) :
    ∃ r, decoder.static_pair i = ok r ∧
      match r with
      | none => Qpack.staticEntry i.val = none
      | some p => ∃ e, Qpack.staticEntry i.val = some e ∧ Nonempty (StaticHolds p e) := by
  unfold decoder.static_pair
  by_cases hge : i ≥ decoder.STATIC_COUNT
  · have hge' : 99 ≤ i.val := by
      rw [← static_count_val]; exact (UScalar.le_equiv _ _).mp hge
    simp only [hge, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    exact List.getElem?_eq_none (by rw [Qpack.staticTable_length]; exact hge')
  · have hlt : i.val < 99 := by
      rw [← static_count_val]
      exact Nat.lt_of_not_le fun h => hge ((UScalar.le_equiv _ _).mpr h)
    simp only [hge, ↓reduceIte, lift, bind_ok]
    have hcv : (UScalar.cast .Usize i).val = i.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
      omega
    generalize UScalar.cast .Usize i = u at hcv
    have hlen : qpack.STATIC_ROWS.val.length = 99 := by
      rw [Array.property]; rfl
    obtain ⟨row, hrow, hrowv⟩ := ok_of_spec (Array.index_usize_spec qpack.STATIC_ROWS u
      (by simp only [Array.length, hlen, hcv]; omega))
    rw [hrow]
    obtain ⟨a, b, c, d⟩ := row
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    have hall := List.all_eq_true.mp staticAgrees_true i.val (List.mem_range.mpr hlt)
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hlt),
      List.getElem?_eq_getElem (by rw [Qpack.staticTable_length]; exact hlt)] at hall
    simp only [hcv] at hrowv
    rw [← hrowv] at hall
    refine ⟨Qpack.staticTable[i.val]'(by rw [Qpack.staticTable_length]; exact hlt),
      List.getElem?_eq_getElem _, ?_⟩
    simp only [rowHolds, Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hall
    exact ⟨{
      ns := _, nl := _, vs := _, vl := _, eq := rfl,
      nameBound := by simp only [core.convert.num.FromUsizeU16.from_val_eq]; exact h1,
      valueBound := by simp only [core.convert.num.FromUsizeU16.from_val_eq]; exact h2,
      nameEq := by simp only [core.convert.num.FromUsizeU16.from_val_eq]; exact h3,
      valueEq := by simp only [core.convert.num.FromUsizeU16.from_val_eq]; exact h4 }⟩

end QpackRefines
