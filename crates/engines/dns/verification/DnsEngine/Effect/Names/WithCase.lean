import FictionetEngineDns
import Library
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Names.Flip

/-! # `names::Name::with_case`, the one place proofs read it

`Name::with_case` walks each label of `self.wire` up to `self.len`, flipping
ASCII letter octets according to `case` via `names::flip` and keeping every
label length octet and non-letter octet unchanged. `with_case_eq` is the only
proof that unfolds `names.Name.with_case`, `names.Name.with_case_loop0`, or
`names.Name.with_case_loop0_loop0`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Names

/-- A `Usize` index below 255 for a wire-name octet. -/
abbrev wireIdx (i : Nat) (h : i < 255) : Usize :=
  UScalar.ofNatCore i (by scalar_tac)

/-- Applies `flipOctet` to octets `at_ + k .. at_ + tag` (within 255) of
`out.wire`, reading source octets from `a` and case bits from `case`. -/
def withCaseLabel (a : Array U8 255#usize) (case : Array U8 32#usize)
    (out : names.Name) (at_ tag k : Nat) : names.Name :=
  if k ≤ tag then
    let i := at_ + k
    let out1 :=
      if h : i < 255 then
        let b := a.val[i]'(by rw [a.property]; exact h)
        let cb := case.val[i / 8]'(by rw [case.property]; change i / 8 < 32; omega)
        let shifted := UScalar.ofNatCore (cb.val >>> (i % 8)) (by
          have hcb := cb.hBounds
          simp only [UScalarTy.numBits] at hcb
          have hle : cb.val >>> (i % 8) ≤ cb.val := Nat.shiftRight_le _ _
          change cb.val >>> (i % 8) < 256
          omega)
        let flipped := flipOctet b shifted
        { out with wire := Std.Array.set out.wire (wireIdx i h) flipped }
      else out
    withCaseLabel a case out1 at_ tag (k + 1)
  else out
termination_by tag + 1 - k

/-- Outer label walk of `Name::with_case` from `at_` up to `len`. -/
def withCaseLoop (a : Array U8 255#usize) (case : Array U8 32#usize)
    (out : names.Name) (len at_ : Nat) : names.Name :=
  if h : at_ < len then
    if ha : at_ < 255 then
      let tag := (a.val[at_]'(by rw [a.property]; exact ha)).val
      if tag = 0 then out
      else
        let out1 := withCaseLabel a case out at_ tag 1
        withCaseLoop a case out1 len (at_ + tag + 1)
    else out
  else out
termination_by len - at_

/-- Pure model of `names::Name::with_case`. -/
def withCase (self : names.Name) (case : Array U8 32#usize) : names.Name :=
  withCaseLoop self.wire case self self.len.val 0

private theorem with_case_inner_eq (a : Array U8 255#usize) (case : Array U8 32#usize)
    (at_ tag : Usize) (hat : at_.val < 255) (htag : tag.val ≤ 255) :
    ∀ (n : Nat) (k : Usize) (out : names.Name), tag.val + 1 - k.val = n →
      names.Name.with_case_loop0_loop0 a case out at_ tag k =
        ok (withCaseLabel a case out at_.val tag.val k.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k out hn
  unfold names.Name.with_case_loop0_loop0
  rw [withCaseLabel]
  by_cases hle : k <= tag
  · have hle' : k.val ≤ tag.val := by scalar_tac
    simp only [hle, hle', ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := Library.usize_add_ok at_ k (by scalar_tac)
    rw [hi, bind_ok]
    obtain ⟨k1, hk1, hk1v⟩ := Library.usize_add_ok k 1#usize (by scalar_tac)
    by_cases hilt : i < 255#usize
    · have hilt' : at_.val + k.val < 255 := by scalar_tac
      simp only [hilt, hilt', ↓reduceIte, ↓reduceDIte]
      have haidx : Array.index_usize a i =
          ok (a.val[at_.val + k.val]'(by rw [a.property]; exact hilt')) := by
        rw [DnsEffect.Lib.array_index_ok a i (by rw [a.property]; scalar_tac)]
        congr 1; simp only [hiv]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.div_spec (x := i) (y := 8#usize)
        (by decide))
      have hi2val : i2.val = (at_.val + k.val) / 8 := by
        simpa [hiv] using hi2v
      have hcaseidx : Array.index_usize case i2 =
          ok (case.val[(at_.val + k.val) / 8]'(by rw [case.property]; change _ < 32; omega)) := by
        rw [DnsEffect.Lib.array_index_ok case i2 (by rw [case.property]; change i2.val < 32; omega)]
        congr 1; simp only [hi2val]
      obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.rem_spec (x := i) (y := 8#usize)
        (by decide))
      have hi4val : i4.val = (at_.val + k.val) % 8 := by
        simpa [hiv] using hi4v
      obtain ⟨i5, hi5, hi5v, _⟩ := Library.ok_of_spec
        (U8.ShiftRight_spec (case.val[(at_.val + k.val) / 8]'(by rw [case.property]; change _ < 32; omega)) i4
          (by omega))
      have hi5eq : i5 = UScalar.ofNatCore
          ((case.val[(at_.val + k.val) / 8]'(by rw [case.property]; change _ < 32; omega)).val >>>
            ((at_.val + k.val) % 8)) (by
              have hcb := (case.val[(at_.val + k.val) / 8]'(by rw [case.property]; change _ < 32; omega)).hBounds
              simp only [UScalarTy.numBits] at hcb
              have hle := Nat.shiftRight_le
                (case.val[(at_.val + k.val) / 8]'(by rw [case.property]; change _ < 32; omega)).val
                ((at_.val + k.val) % 8)
              change _ < 256; omega) := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.ofNatCore_val_eq, hi5v, hi4val]
      obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (Array.update_spec out.wire i
        (flipOctet (a.val[at_.val + k.val]'(by rw [a.property]; exact hilt')) i5) (by scalar_tac))
      have hieq : i = wireIdx (at_.val + k.val) hilt' :=
        UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq, hiv])
      have ha1eq : a1 = Std.Array.set out.wire (wireIdx (at_.val + k.val) hilt')
          (flipOctet (a.val[at_.val + k.val]'(by rw [a.property]; exact hilt')) i5) :=
        ha1v.trans (congrArg (fun x => Std.Array.set out.wire x _) hieq)
      rw [haidx, bind_ok, hi2, bind_ok, hcaseidx, bind_ok, hi4, bind_ok, hi5, bind_ok,
        flip_eq, bind_ok, ha1, bind_ok, bind_ok, hk1, bind_ok]
      rw [ih (tag.val + 1 - k1.val) (by simp at hk1v; omega) k1 _ rfl]
      simp only [ha1eq, hi5eq, hk1v, show (1#usize).val = 1 from rfl]
    · have hige : ¬ at_.val + k.val < 255 := by scalar_tac
      simp only [hilt, hige, ↓reduceIte, ↓reduceDIte, bind_ok, hk1]
      rw [ih (tag.val + 1 - k1.val) (by simp at hk1v; omega) k1 out rfl]
      simp only [hk1v, show (1#usize).val = 1 from rfl]
  · have hgt : ¬ k.val ≤ tag.val := by scalar_tac
    simp only [hle, hgt, ↓reduceIte]

private theorem with_case_outer_eq (a : Array U8 255#usize) (case : Array U8 32#usize)
    (len : Usize) (hlen : len.val ≤ 255) :
    ∀ (n : Nat) (at_ : Usize) (out : names.Name), len.val - at_.val = n →
      names.Name.with_case_loop0 a case out len at_ =
        ok (withCaseLoop a case out len.val at_.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro at_ out hn
  unfold names.Name.with_case_loop0
  rw [withCaseLoop]
  by_cases hlt : at_ < len
  · have hlt' : at_.val < len.val := by scalar_tac
    have hat255 : at_.val < 255 := by omega
    simp only [hlt, hlt', hat255, ↓reduceIte, ↓reduceDIte]
    have haidx := DnsEffect.Lib.array_index_ok a at_ (by rw [a.property]; exact hat255)
    rw [haidx, bind_ok, lift, bind_ok]
    set tagB := a.val[at_.val]'(by rw [a.property]; exact hat255)
    have htagv : (UScalar.cast .Usize tagB).val = tagB.val := by scalar_tac
    have htag255 : (UScalar.cast .Usize tagB).val ≤ 255 := by
      have hb := tagB.hBounds; simp only [UScalarTy.numBits] at hb; omega
    by_cases hz : tagB.val = 0
    · have hcast0 : UScalar.cast .Usize tagB = 0#usize :=
        UScalar.eq_of_val_eq (by rw [htagv, hz]; rfl)
      simp only [hcast0, hz, ↓reduceIte]
    · have hcastNe : ¬ UScalar.cast .Usize tagB = 0#usize := by
        intro h; apply hz; rw [← htagv, h]; rfl
      simp only [hcastNe, hz, ↓reduceIte]
      rw [with_case_inner_eq a case at_ (UScalar.cast .Usize tagB) hat255 htag255
        _ 1#usize out rfl, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := Library.usize_add_ok (UScalar.cast .Usize tagB) 1#usize
        (by scalar_tac)
      obtain ⟨at1, hat1, hat1v⟩ := Library.usize_add_ok at_ i1 (by scalar_tac)
      rw [hi1, bind_ok, hat1, bind_ok]
      have hat1eq : at1.val = at_.val + tagB.val + 1 := by
        simp at hi1v; omega
      rw [ih (len.val - at1.val) (by omega) at1 _ rfl]
      simp only [htagv, hat1eq, show (1#usize).val = 1 from rfl]
  · have hge : ¬ at_.val < len.val := by scalar_tac
    simp only [hlt, hge, ↓reduceIte, ↓reduceDIte]

/-- The effect lemma of `names::Name::with_case`. -/
theorem with_case_eq (self : names.Name) (case : Array U8 32#usize) :
    names.Name.with_case self case = ok (withCase self case) := by
  have hlen : (UScalar.cast .Usize self.len).val = self.len.val := by scalar_tac
  unfold names.Name.with_case withCase
  simp only [lift, bind_ok]
  rw [with_case_outer_eq self.wire case (UScalar.cast .Usize self.len) (by rw [hlen]; scalar_tac)
    _ 0#usize self rfl]
  simp only [hlen, show (0#usize).val = 0 from rfl]

end DnsEffect.Names
