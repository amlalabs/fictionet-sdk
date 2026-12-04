import DnsEngine.Lemmas.Resolver.TickInv

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

/-! ## Closing idle connections -/

theorem outstanding_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (wake.Dns.outstanding s key) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold wake.Dns.outstanding at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨b1, q, hq, rfl⟩ := h'
    exact h.output rfl (queue_any_good _ _ _ h.queue _ hq) rfl rfl

theorem close_if_idle_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : Inv cfg d s) :
    Ok (tick.Dns.close_if_idle s at_) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold tick.Dns.close_if_idle at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨c, _, idle, _hr10⟩ := h'; obtain ⟨-, h'⟩ := _hr10
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨i, -, h'⟩ := h'
      split at h'
      · rw [ok_eq_ok] at h'; subst h'; exact h
      · ok_simp h'
        obtain ⟨b, s1, hs1, h'⟩ := h'
        have hi1 := outstanding_inv s _ h _ hs1
        split at h'
        · rw [ok_eq_ok] at h'; subst h'; exact hi1
        · ok_simp h'
          obtain ⟨b1, -, h'⟩ := h'
          split at h'
          · ok_simp h'
            obtain ⟨i1, a, _, _hr9⟩ := h'; obtain ⟨s2, hs2, rfl⟩ := _hr9
            refine enqueue_inv _ (Queued.Close c.key) ?_ trivial s2 hs2
            exact hi1.same rfl rfl rfl rfl
          · rw [ok_eq_ok] at h'; subst h'; exact hi1

theorem close_idle_loop_inv {cfg : Config P X} {d : List (U16 × U16)} :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.close_idle_loop s at_)
        (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s') := by
  apply tick.Dns.close_idle_loop.fixpoint_induct
    (motive := fun f => ∀ s at_, Ok (f s at_)
      (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s'))
  · exact Ok.admissible2 (fun s _ r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s')
  · intro f ih s at_ r h hs
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      have hs1 := close_if_idle_inv s at_ hs _ h1
      split at h
      · exact ih s1 at_ r h hs1
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih s1 at1 r h hs1
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl⟩

theorem close_idle_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (h : Inv cfg d s) :
    Ok (tick.Dns.close_idle s) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.close_idle at h'
  ok_simp h'
  obtain ⟨i, i1, i2, _hr5⟩ := h'; obtain ⟨i3, o, o1, _hr6⟩ := _hr5; obtain ⟨q, c, sl, _hr7⟩ := _hr6
  obtain ⟨s1, a, a1, _hr8⟩ := _hr7; obtain ⟨hl, rfl⟩ := _hr8
  obtain ⟨s2, hs2, he⟩ := close_idle_loop_inv s 0#usize _ hl h
  simp only [loopFields', Prod.mk.injEq] at he
  obtain ⟨_, _, _, _hr2⟩ := he; obtain ⟨_, rfl, _, _hr3⟩ := _hr2; obtain ⟨rfl, rfl, rfl, _hr4⟩ := _hr3
  obtain ⟨-, -, -⟩ := _hr4
  exact hs2.same rfl rfl rfl rfl

/-- `Transition.tick` keeps the invariant. -/
theorem tick_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (elapsed : U64) (h : Inv cfg d s) :
    Ok (tick.Dns.tick s elapsed) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.tick at h'
  ok_simp h'
  obtain ⟨s1, h1, s2, _hr1⟩ := h'; obtain ⟨h2, h3⟩ := _hr1
  exact close_idle_inv _ (service_inv _ (advance_inv _ _ h _ h1) _ h2) _ h3

end DnsResolverInv
