import FictionetEngineDns

/-! # `responder::write::Server::section_size`, the one place proofs read it

`section_size from upto` adds up the wire sizes (`record_size`) of the
sections arena's rows `from` to `upto` (each read with `Server::row`),
saturating at the largest `usize`. `SizeWalk` is its loop, one row a step. -/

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


variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- The loop from row `n` with the sum `size` so far, answering `res`. -/
inductive SizeWalk (s : responder.Server M Z R B O S X) (upto : Std.Usize) :
    Std.Usize → Std.Usize → Std.Usize → Prop
  /-- Past row `to`: the sum. -/
  | done {size n : Std.Usize} (stop : upto.val ≤ n.val) : SizeWalk s upto size n size
  /-- Row `n` read and sized, its size added, then the rest. -/
  | step {size n next res i : Std.Usize} {r : fictionet_proto_dns.dns_message.Record}
      (more : n.val < upto.val) (row : responder.write.Server.row mem s n = ok r)
      (sized : responder.write.record_size r = ok i) (succ : next.val = n.val + 1)
      (rest : SizeWalk s upto (core.num.Usize.saturating_add size i) next res) :
      SizeWalk s upto size n res

private theorem loop_iff (s : responder.Server M Z R B O S X) (upto : Std.Usize) :
    ∀ (k : Nat) (size n res : Std.Usize), upto.val - n.val = k →
      (responder.write.Server.section_size_loop mem s upto size n = ok res ↔
        SizeWalk mem s upto size n res) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro size n res hk
  unfold responder.write.Server.section_size_loop
  by_cases hlt : n < upto
  · have hnl : n.val < upto.val := hlt
    simp only [hlt, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
      obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
      simp only [lift, bind_ok] at h
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok.mp h
      have hn1v := (add_iff _ _ _).mp hn1
      exact .step hnl hr hi hn1v ((ih (upto.val - n1.val) (by simp at hn1v; omega) _ n1 res rfl).mp h)
    · intro w
      cases w with
      | done stop => omega
      | @step _ _ next _ i r _ row sized succ rest =>
        rw [bind_eq_ok]
        refine ⟨r, row, ?_⟩
        rw [bind_eq_ok]
        refine ⟨i, sized, ?_⟩
        simp only [lift, bind_ok]
        rw [bind_eq_ok]
        exact ⟨next, (add_iff _ _ _).mpr succ,
          (ih (upto.val - next.val) (by omega) _ next res rfl).mpr rest⟩
  · simp only [hlt, ↓reduceIte, ok.injEq]
    have hge : upto.val ≤ n.val := by scalar_tac
    constructor
    · rintro rfl; exact .done hge
    · intro w
      cases w with
      | done _ => rfl
      | step more _ _ _ _ => omega

/-- The effect lemma of `Server::section_size`: the walk from row `from` with
the sum `0`. -/
theorem section_size_effect (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (from_ upto res : Std.Usize) :
    responder.write.Server.section_size mem s rp from_ upto = ok res ↔
      SizeWalk mem s upto 0#usize from_ res :=
  loop_iff mem s upto _ 0#usize from_ res rfl

end DnsEffect.Responder.Write
