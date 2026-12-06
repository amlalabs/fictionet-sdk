import FictionetEngineDns
import Library
import DnsEngine.Effect.Responder.Write.Additional

/-! # `responder::write::Reply::records`, the one place proofs read it

The number of records in a reply: its answers, its authorities and its
ADDITIONAL count (`Reply::additional`). It fails only when the sum overflows. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write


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

/-- The effect lemma of `Reply::records`, stated with `Reply::additional`. -/
theorem records_effect (rp : responder.write.Reply) (n : Std.Usize) :
    responder.write.Reply.records rp = ok n ↔
      ∃ a : Std.Usize, responder.write.Reply.additional rp = ok a ∧
        n.val = rp.answers.val + rp.authorities.val + a.val := by
  unfold responder.write.Reply.records
  constructor
  · intro h
    obtain ⟨i, hi, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨a, ha, h⟩ := Library.bind_eq_ok.mp h
    exact ⟨a, ha, by rw [(add_iff _ _ _).mp h, (add_iff _ _ _).mp hi]⟩
  · rintro ⟨a, ha, e⟩
    have hn := n.hBounds
    obtain ⟨i, hi, hiv⟩ := ok_of_spec
      (UScalar.add_spec (x := rp.answers) (y := rp.authorities) (by scalar_tac))
    rw [Library.bind_eq_ok]
    refine ⟨i, hi, ?_⟩
    rw [Library.bind_eq_ok]
    exact ⟨a, ha, (add_iff _ _ _).mpr (by omega)⟩

/-- The record count, as a number. -/
theorem records_val {rp : responder.write.Reply} {n : Std.Usize}
    (h : responder.write.Reply.records rp = ok n) :
    n.val = rp.answers.val + rp.authorities.val + additionalCount rp := by
  obtain ⟨a, ha, e⟩ := (records_effect rp n).mp h
  rw [e, (additional_effect rp a).mp ha]

@[step] theorem records_spec (rp : responder.write.Reply)
    (h : rp.answers.val + rp.authorities.val + additionalCount rp ≤ Usize.max) :
    responder.write.Reply.records rp ⦃ n => n.val = rp.answers.val + rp.authorities.val +
      additionalCount rp ⦄ := by
  obtain ⟨a, ha⟩ := ok_of_spec (additional_spec rp (by omega))
  obtain ⟨n, hn⟩ := usize_of (rp.answers.val + rp.authorities.val + a.val) (by omega)
  rw [(records_effect rp n).mpr ⟨a, ha.1, hn⟩]
  simp only [WP.spec_ok]
  rw [hn, ha.2]

end DnsEffect.Responder.Write
