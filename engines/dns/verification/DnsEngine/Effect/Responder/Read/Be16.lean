import FictionetEngineDns

/-! # `responder::read::be16`, the one place proofs read it

`be16` reads the big-endian 16-bit value of the octets `names::octet` reads
at `at` and `at + 1`. It fails only when `at + 1` overflows. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Responder.Read

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]
private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all
private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

private theorem word_val (hi lo : Std.U8) (sh : Std.U16)
    (hshv : sh.val = (UScalar.cast .U16 hi).val <<< (8#i32).toNat % UScalar.size .U16) :
    (sh ||| UScalar.cast .U16 lo).val = hi.val * 256 + lo.val := by
  have hb0 : hi.val < 256 := by scalar_tac
  have hb1 : lo.val < 256 := by scalar_tac
  have hc0 : (UScalar.cast .U16 hi).val = hi.val := by scalar_tac
  have hc1 : (UScalar.cast .U16 lo).val = lo.val := by scalar_tac
  have hhiv : sh.val = hi.val * 256 := by
    rw [hc0, Nat.shiftLeft_eq] at hshv
    have hsize : UScalar.size .U16 = 65536 := by rw [UScalar.size_def]; decide
    rw [hsize, show (8#i32).toNat = 8 by decide] at hshv
    rw [hshv, show (2 : Nat) ^ 8 = 256 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UScalar.val_or, hhiv, hc1]
  have hshift : hi.val * 256 = hi.val <<< 8 := by rw [Nat.shiftLeft_eq]
  rw [hshift, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.val < 2 ^ 8), Nat.shiftLeft_eq]

/-- A run of `read::be16` at `at`: the octets `names::octet` reads at `at` and
at `at + 1`, high octet first. -/
inductive Be16 (x : Slice Std.U8) (at_ : Std.Usize) : Std.U16 → Prop
  | read {hi lo : Std.U8} {next : Std.Usize} {v : Std.U16}
      (high : responder.names.octet x at_ = ok hi) (after : next.val = at_.val + 1)
      (low : responder.names.octet x next = ok lo) (value : v.val = hi.val * 256 + lo.val) :
      Be16 x at_ v

/-- The effect lemma of `read::be16`. -/
theorem be16_effect (x : Slice Std.U8) (at_ : Std.Usize) (v : Std.U16) :
    responder.read.be16 x at_ = ok v ↔ Be16 x at_ v := by
  constructor
  · intro e
    unfold responder.read.be16 at e
    obtain ⟨hi, hhi, e⟩ := bind_eq_ok.mp e
    simp only [lift, bind_ok] at e
    obtain ⟨i2, hi2, e⟩ := bind_eq_ok.mp e
    obtain ⟨i3, hi3, e⟩ := bind_eq_ok.mp e
    obtain ⟨lo, hlo, e⟩ := bind_eq_ok.mp e
    simp only [lift, bind_ok, ok.injEq] at e
    obtain ⟨sh, hsh, hshv, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
      (x := UScalar.cast .U16 hi) (y := 8#i32) (size := UScalar.size .U16)
      (by decide) (by decide) rfl)
    rw [hsh, ok.injEq] at hi2
    subst hi2 e
    exact .read hhi ((add_iff _ _ _).mp hi3) hlo (word_val hi lo sh hshv)
  · intro w
    cases w with
    | @read hi lo next v high after low value =>
    obtain ⟨sh, hsh, hshv, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
      (x := UScalar.cast .U16 hi) (y := 8#i32) (size := UScalar.size .U16)
      (by decide) (by decide) rfl)
    unfold responder.read.be16
    rw [high, bind_ok]
    simp only [lift, bind_ok]
    rw [hsh, bind_ok, (add_iff _ _ _).mpr after, bind_ok, low, bind_ok]
    simp only [lift, bind_ok, ok.injEq]
    exact UScalar.eq_of_val_eq ((word_val hi lo sh hshv).trans value.symm)

end DnsEffect.Responder.Read
