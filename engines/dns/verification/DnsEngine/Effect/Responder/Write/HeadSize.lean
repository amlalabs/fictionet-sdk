import FictionetEngineDns

/-! # `responder::write::Server::head_size`, the one place proofs read it

The size of a reply's header and question section: 12 octets, plus the
echoed question's name and its 4 octets of TYPE and CLASS when the reply
echoes it. -/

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


variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- The header and question size, as a number. -/
def headSize (rp : responder.write.Reply) : Nat :=
  if rp.echo then 12 + rp.qname_len.val + 4 else 12

/-- The effect lemma of `Server::head_size`; it fails only when the sum overflows. -/
theorem head_size_effect (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (n : Std.Usize) :
    responder.write.Server.head_size mem s rp = ok n ↔ n.val = headSize rp := by
  unfold responder.write.Server.head_size headSize
  cases hecho : rp.echo
  · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq]
    constructor
    · rintro rfl; rfl
    · intro e; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  · simp only [↓reduceIte]
    constructor
    · intro h
      obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
      rw [(add_iff _ _ _).mp h, (add_iff _ _ _).mp hi]
      rfl
    · intro e
      have hn := n.hBounds
      obtain ⟨i, hi, hiv⟩ := ok_of_spec
        (UScalar.add_spec (x := 12#usize) (y := rp.qname_len) (by scalar_tac))
      rw [bind_eq_ok]
      exact ⟨i, hi, (add_iff _ _ _).mpr (by simp at hiv ⊢; omega)⟩

@[step] theorem head_size_spec (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (h : headSize rp ≤ Usize.max) :
    responder.write.Server.head_size mem s rp ⦃ n => n.val = headSize rp ⦄ := by
  obtain ⟨n, hn⟩ := usize_of (headSize rp) h
  rw [(head_size_effect mem s rp n).mpr hn]
  simpa using hn

end DnsEffect.Responder.Write
