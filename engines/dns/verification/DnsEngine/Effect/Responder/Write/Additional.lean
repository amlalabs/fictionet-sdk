import FictionetEngineDns

/-! # `responder::write::Reply::additional`, the one place proofs read it

The ADDITIONAL count of a reply: its OPT record (if any), its glue and its
extra records. It fails only when that sum overflows. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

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

private theorem usize_of (k : Nat) (h : k ≤ Usize.max) : ∃ n : Std.Usize, n.val = k :=
  ⟨UScalar.ofNatCore k (by scalar_tac), UScalar.ofNatCore_val_eq _⟩

/-- The ADDITIONAL count, as a number. -/
def additionalCount (rp : responder.write.Reply) : Nat :=
  (if rp.opt then 1 else 0) + rp.glue.val + rp.extra.val

/-- The effect lemma of `Reply::additional`. -/
theorem additional_effect (rp : responder.write.Reply) (n : Std.Usize) :
    responder.write.Reply.additional rp = ok n ↔ n.val = additionalCount rp := by
  unfold responder.write.Reply.additional additionalCount
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    have hov : o.val = if rp.opt then 1 else 0 := by
      cases hopt : rp.opt <;>
        simp only [hopt, Bool.false_eq_true, ↓reduceIte, ok.injEq] at ho <;> (subst ho; rfl)
    rw [(add_iff _ _ _).mp h, (add_iff _ _ _).mp hi, hov]
  · intro e
    have hn := n.hBounds
    have hov : ∃ o : Std.Usize, (if rp.opt then ok 1#usize else ok 0#usize) = ok o ∧
        o.val = if rp.opt then 1 else 0 := by
      cases rp.opt
      · exact ⟨0#usize, rfl, rfl⟩
      · exact ⟨1#usize, rfl, rfl⟩
    obtain ⟨o, ho, hov⟩ := hov
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := o) (y := rp.glue) (by scalar_tac))
    rw [bind_eq_ok]
    refine ⟨o, ho, ?_⟩
    rw [bind_eq_ok]
    exact ⟨i, hi, (add_iff _ _ _).mpr (by omega)⟩

@[step] theorem additional_spec (rp : responder.write.Reply)
    (h : additionalCount rp ≤ Usize.max) :
    responder.write.Reply.additional rp ⦃ n => n.val = additionalCount rp ⦄ := by
  obtain ⟨n, hn⟩ := usize_of (additionalCount rp) h
  rw [(additional_effect rp n).mpr hn]
  simpa using hn

end DnsEffect.Responder.Write
