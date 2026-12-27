import FictionetEngineDns

/-! # `responder::stage_fits` and `STAGE_HEADROOM`, the one place proofs read them

`stage_fits len` holds when a stage of `len` octets ends at least
`STAGE_HEADROOM` (65,600) octets before the largest `usize`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem STAGE_HEADROOM_eq : responder.STAGE_HEADROOM = 65600#usize := by
  unfold responder.STAGE_HEADROOM; rfl

theorem STAGE_HEADROOM_val : responder.STAGE_HEADROOM.val = 65600 := by
  rw [STAGE_HEADROOM_eq]; rfl

/-- The effect lemma of `stage_fits`: whether `len + 65,600` is at most the
largest `usize`; it never fails. -/
theorem stage_fits_eq (len : Std.Usize) :
    responder.stage_fits len = ok (decide (len.val + 65600 ≤ Usize.max)) := by
  unfold responder.stage_fits
  have hm : (core.num.Usize.MAX).val = Usize.max := by simp [core.num.Usize.MAX]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec
    (UScalar.sub_spec (x := core.num.Usize.MAX) (y := responder.STAGE_HEADROOM)
      (by rw [hm, STAGE_HEADROOM_val]; scalar_tac))
  rw [hi, bind_ok]
  have hiv' : i.val = Usize.max - 65600 := by rw [hiv.1, hm, STAGE_HEADROOM_val]
  have hmax : 65600 ≤ Usize.max := by scalar_tac
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h; have : len.val ≤ i.val := h; omega
  · intro h; show len.val ≤ i.val; omega

@[step] theorem stage_fits_spec (len : Std.Usize) :
    responder.stage_fits len ⦃ b => b = decide (len.val + 65600 ≤ Usize.max) ⦄ := by
  rw [stage_fits_eq]; simp

end DnsEffect.Responder
