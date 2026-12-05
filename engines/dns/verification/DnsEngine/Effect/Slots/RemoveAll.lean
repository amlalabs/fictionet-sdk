import FictionetEngineDns
import DnsEngine.Effect.Slots.RemoveAt
import DnsEngine.Effect.Slots.FindFrom

/-! # `Slots::remove_all`, the one place proofs read it

`remove_all` searches for the first entry the row test picks, and while the
position it finds is below the count, removes the entry there and searches
again from that position. `RemoveAllFrom` states that loop as a relation over
its rounds, each stated with `remove_at` and `find_from`;
`remove_all_effect` is the only proof that reads the loop
`slots.Slots.remove_all_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Slots

variable {T K : Type} {N : Usize}

/-- The rounds of `remove_all` from position `at_`. -/
inductive RemoveAllFrom (copy : core.marker.Copy T) (inst : table.Test K T) (test : K) :
    slots.Slots T N → Usize → slots.Slots T N → Prop
  | done {s : slots.Slots T N} {at_ : Usize} (h : s.count.val ≤ at_.val) :
      RemoveAllFrom copy inst test s at_ s
  | step {s s1 s' : slots.Slots T N} {at_ at1 : Usize} (h : at_.val < s.count.val)
      (rm : slots.Slots.remove_at copy s at_ = ok s1)
      (find : slots.Slots.find_from copy inst s1 test at_ = ok at1)
      (rest : RemoveAllFrom copy inst test s1 at1 s') :
      RemoveAllFrom copy inst test s at_ s'

section
unseal Result

private theorem returns_admissible {α : Type} (value : α) (property : Prop) :
    Lean.Order.admissible (fun call : Result α => call = ok value → property) := by
  intro chain isChain proved returns
  exact proved _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem (c := chain) (value := value) isChain
    returns) rfl

end

private def Rets {γ : Type} (call : Result γ) (P : γ → Prop) : Prop := ∀ r, call = ok r → P r

private theorem rets_admissible {γ : Type} (P : γ → Prop) :
    Lean.Order.admissible (fun call : Result γ => Rets call P) := by
  apply Lean.Order.admissible_pi
  intro r
  exact returns_admissible r (P r)

private theorem rets_admissible2 {α β : Sort _} {γ : Type} (P : α → β → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → Result γ => ∀ a b, Rets (f a b) (P a b)) := by
  apply Lean.Order.admissible_pi
  intro a
  apply Lean.Order.admissible_apply (fun a (g : β → Result γ) => ∀ b, Rets (g b) (P a b)) a
  apply Lean.Order.admissible_pi
  intro b
  exact Lean.Order.admissible_apply (fun b (g : Result γ) => Rets g (P a b)) b
    (rets_admissible (P a b))

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-- A finished loop is a run of rounds. -/
private theorem loop_sound (copy : core.marker.Copy T) (inst : table.Test K T) (test : K) :
    ∀ (s : slots.Slots T N) (at_ : Usize),
      Rets (slots.Slots.remove_all_loop copy inst s test at_) (fun r =>
        RemoveAllFrom copy inst test s at_ { s with rows := r.1, order := r.2.1, count := r.2.2 }) := by
  apply slots.Slots.remove_all_loop.fixpoint_induct
    (motive := fun f => ∀ (s : slots.Slots T N) (at_ : Usize),
      Rets (f s at_) (fun r =>
        RemoveAllFrom copy inst test s at_ { s with rows := r.1, order := r.2.1, count := r.2.2 }))
  · exact rets_admissible2 (fun (s : slots.Slots T N) (at_ : Usize)
      (r : Array T N × Array U16 N × Usize) =>
      RemoveAllFrom copy inst test s at_ { s with rows := r.1, order := r.2.1, count := r.2.2 })
  · intro f ih s at_ r h
    dsimp only at h
    split at h
    · rename_i hlt
      obtain ⟨s1, hrm, h⟩ := bind_ok_inv h
      obtain ⟨at1, hfind, h⟩ := bind_ok_inv h
      exact .step hlt hrm hfind (ih s1 at1 r h)
    · rename_i hge
      rw [ok.injEq] at h
      subst h
      exact .done (by scalar_tac)

/-- A run of rounds is what the loop answers. -/
private theorem loop_complete (copy : core.marker.Copy T) (inst : table.Test K T) (test : K)
    {s s' : slots.Slots T N} {at_ : Usize} (h : RemoveAllFrom copy inst test s at_ s') :
    slots.Slots.remove_all_loop copy inst s test at_ = ok (s'.rows, s'.order, s'.count) := by
  induction h with
  | @done s at_ h =>
    unfold slots.Slots.remove_all_loop
    simp only [show ¬ (at_ < s.count) from Nat.not_lt.mpr h, ↓reduceIte]
  | @step s s1 s' at_ at1 h rm find _ ih =>
    unfold slots.Slots.remove_all_loop
    simp only [show at_ < s.count from h, ↓reduceIte, rm, find, bind_ok, ih]

/-- The effect of `Slots::remove_all`: the first search, then the rounds. -/
theorem remove_all_effect (copy : core.marker.Copy T) (inst : table.Test K T)
    (s s' : slots.Slots T N) (test : K) :
    slots.Slots.remove_all copy inst s test = ok s' ↔
      ∃ at_, slots.Slots.find_from copy inst s test 0#usize = ok at_ ∧
        RemoveAllFrom copy inst test s at_ s' := by
  unfold slots.Slots.remove_all
  constructor
  · intro h
    obtain ⟨at_, hfind, h⟩ := bind_ok_inv h
    obtain ⟨⟨a, a1, i⟩, hloop, h⟩ := bind_ok_inv h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    rw [ok.injEq] at h
    subst h
    exact ⟨at_, hfind, loop_sound copy inst test s at_ _ hloop⟩
  · rintro ⟨at_, hfind, hrun⟩
    rw [hfind, bind_ok, loop_complete copy inst test hrun, bind_ok]
    try simp only [Aeneas.Std.uncurry_apply_pair]

/-- `remove_all` keeps the rows. -/
theorem RemoveAllFrom.rows {copy : core.marker.Copy T} {inst : table.Test K T} {test : K}
    {s s' : slots.Slots T N} {at_ : Usize} (h : RemoveAllFrom copy inst test s at_ s') :
    s'.rows = s.rows := by
  induction h with
  | done _ => rfl
  | step _ rm _ _ ih => rw [ih, ((remove_at_effect copy _ _ _).mp rm).rows]

/-- `remove_all` never adds entries. -/
theorem RemoveAllFrom.count_le {copy : core.marker.Copy T} {inst : table.Test K T} {test : K}
    {s s' : slots.Slots T N} {at_ : Usize} (h : RemoveAllFrom copy inst test s at_ s') :
    s'.count.val ≤ s.count.val := by
  induction h with
  | done _ => exact le_refl _
  | step _ rm _ _ ih => exact Nat.le_trans ih ((remove_at_effect copy _ _ _).mp rm).count_le

end DnsEffect.Slots
