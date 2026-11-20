module

public import CodecMeaning.Read
public import CodecMeaning.Uint

@[expose] public section

/-! # Fixed-size structs: the part every one shares

`layout_fixed!` writes, for a fixed-size struct, only its decode, encode and
rule; `fixed_read` (the slice read) and `Gathered` (the parser) are the same
code for every struct. The facts here are proved once over that code:
`fixed_read_sound` says the slice read gives only what the struct's spec
reads, from the struct's decode and rule; `u16be_get` says what a field's
two octets give. A struct's own proof supplies its decode and rule. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning

/-- The byte at a place a slice holds. -/
theorem slice_get (sl : Slice U8) (i : Usize) (h : i.val < sl.val.length) :
    Slice.index_usize sl i = ok sl.val[i.val] := by
  obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Slice.index_usize_spec sl i h)
  rw [hx, hxv]

/-- `fixed_read` for a struct of `N` octets: when the struct's decode and
its rules on every `N` octets give what its spec `D` reads, the slice read
gives only what `D` reads. -/
theorem fixed_read_sound {F E : Type} (FI : fixed.Fixed F E) (N : Usize)
    (D : Bytes → Verdict F E) (hN : FI.SIZE = ok N)
    (h : ∀ s : Slice U8, N.val ≤ s.val.length → ∃ v r, FI.decode s = ok v ∧
      FI.rule v N = ok r ∧ (r = .Ok () → D s.val = .last v N.val)) :
    ReadSound (fixed.fixed_read FI) D := by
  intro bytes
  unfold fixed.fixed_read
  rw [hN, bind_ok]
  by_cases hl : Slice.len bytes < N
  · exact ⟨none, by simp [hl], by simp⟩
  · have hlen : N.val ≤ bytes.val.length := by
      have : ¬ (Slice.len bytes).val < N.val := fun h' => hl ((UScalar.lt_equiv _ _).mpr h')
      have h2 : (Slice.len bytes).val = bytes.val.length := by simp
      omega
    obtain ⟨v, r, hd, hr, hD⟩ := h bytes hlen
    simp only [hl, ↓reduceIte, hd, bind_ok, hr]
    rcases r with ⟨⟩ | p
    · refine ⟨some (v, N), rfl, ?_⟩
      intro w n hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact hD rfl
    · exact ⟨none, rfl, by simp⟩

/-- A big-endian `u16` field at `at`: its two octets' number. -/
theorem u16be_get (held : Slice U8) (at_ : Usize) (h : at_.val + 2 ≤ held.val.length) :
    layout.IntU16Be.Insts.Fictionet_codecFixedFixedWireU16.get held at_ =
      ok (uintOf .U16 (beNat ((held.val.drop at_.val).take 2))) := by
  unfold layout.IntU16Be.Insts.Fictionet_codecFixedFixedWireU16.get
  obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize)
    (by scalar_tac))
  have hyv' : y.val = at_.val + 1 := by rw [hyv]; simp
  rw [slice_get held at_ (by omega), bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨z, hz, hzv, _⟩ := Library.ok_of_spec (U16.ShiftLeft_IScalar_spec
    (core.convert.num.FromU16U8.from held.val[at_.val]) 8#i32 (by simp) (by simp))
  rw [hz, bind_ok, hy, bind_ok, slice_get held y (by omega), bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  have hy1 : held.val[y.val]'(by omega) = held.val[at_.val + 1]'(by omega) := by simp [hyv']
  rw [hy1]
  have ha := val_lt held.val[at_.val]
  have hb := val_lt (held.val[at_.val + 1]'(by omega))
  have htake : (held.val.drop at_.val).take 2 =
      [held.val[at_.val], held.val[at_.val + 1]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    rfl
  have hs : U16.size = 65536 := by scalar_tac
  have h8 : (8#i32).toNat = 8 := by decide
  rw [h8, hs] at hzv
  rw [UScalar.val_or, hzv, core.convert.num.FromU16U8.from_val_eq,
    core.convert.num.FromU16U8.from_val_eq, htake, uintOf_val,
    Nat.mod_eq_of_lt (by simp only [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb), Nat.shiftLeft_eq]
  simp [beNat, UScalarTy.numBits]
  omega

/-- Writing a big-endian `u16` field at `at`: its two octets, high first. -/
theorem u16be_put (x : U16) (out : Slice U8) (at_ : Usize) (h : at_.val + 2 ≤ out.val.length) :
    ∃ o, layout.IntU16Be.Insts.Fictionet_codecFixedFixedWireU16.put x out at_ = ok o ∧
      o.val = (out.val.set at_.val (byte (x.val / 256))).set (at_.val + 1) (byte x.val) := by
  unfold layout.IntU16Be.Insts.Fictionet_codecFixedFixedWireU16.put
  obtain ⟨z, hz, hzv, -⟩ := Library.ok_of_spec (U16.ShiftRight_IScalar_spec x 8#i32 (by simp)
    (by simp))
  obtain ⟨o1, ho1, ho1v⟩ := Library.ok_of_spec (Slice.update_spec out at_ (UScalar.cast .U8 z)
    (by simp; omega))
  obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize)
    (by scalar_tac))
  obtain ⟨o2, ho2, ho2v⟩ := Library.ok_of_spec (Slice.update_spec o1 y (UScalar.cast .U8 x)
    (by rw [ho1v]; simp; scalar_tac))
  refine ⟨o2, by simp only [hz, bind_ok, lift, ho1, hy, ho2], ?_⟩
  have hy1 : y.val = at_.val + 1 := by rw [hyv]; simp
  have hb1 : UScalar.cast .U8 z = byte (x.val / 256) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, byte_val, hzv]
    simp [Nat.shiftRight_eq_div_pow]
  have hb2 : UScalar.cast .U8 x = byte x.val := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, byte_val]
    simp
  rw [ho2v, Slice.set_val_eq, ho1v, Slice.set_val_eq, hy1, hb1, hb2]

/-- An offset sum `layout_fixed!` writes, when it fits a `usize`. -/
theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) : a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := b) (by scalar_tac))
  rw [hz]
  exact congrArg ok (UScalar.eq_of_val_eq (by omega))

/-- `held[..n]`: the first `n` octets. -/
theorem slice_prefix (held : Slice U8) (n : Usize) (h : n.val ≤ held.val.length) :
    ∃ s : Slice U8, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) held { «end» := n } = ok s ∧
      s.val = held.val.take n.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · exact ⟨_, rfl, by simp [List.slice]⟩
  · rename_i hn; exact absurd (by simpa [Slice.length] using h) hn

#print axioms fixed_read_sound
#print axioms u16be_get

end CodecMeaning
