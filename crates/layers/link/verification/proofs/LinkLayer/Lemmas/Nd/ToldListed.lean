import LinkLayer.Lemmas.Nd.Moves

/-! # The router IP was told of last is listed

A router leaves the Default Router List only in a step that tells IP of another, or that finds no place for the parameters
(`ToldListed.step`). -/

open Machines
open _root_.Link.Calls (NdState Ev Step parametersUntold)

set_option autoImplicit false

namespace LinkLayerNdRecv

/-- The router IP was told of last is listed, or the parameters wait for one of the `cap` places. -/
def ToldListed (cap : Option Nat) (n : NdState) : Prop :=
  ∀ r, n.routerTold = some r →
    (n.routers r).isSome = true ∨ (r = parametersUntold ∧ cap.any (· ≤ n.owedUp.length) = true)

variable {c : _root_.Link.Calls.Config} {cap : Option Nat} {n₁ n₂ : NdState}

private theorem ToldListed.tells (was : ToldListed cap n₁) (tells : Tells cap n₁ n₂) : ToldListed cap n₂ := by
  obtain ⟨more, -, ⟨owed, told, stays⟩ | ⟨-, told, full⟩ | ⟨-, -, -, listed⟩⟩ := tells <;> intro r is
  · refine (was r (told ▸ is)).imp (stays r is) (And.imp_right fun full => ?_)
    cases cap with
    | none => cases full
    | some => simp only [Option.any_some, decide_eq_true_eq, owed, List.length_append] at full ⊢; omega
  · exact .inr ⟨Option.some.inj (is.symm.trans told), full⟩
  · exact .inl (listed r is)

/-- **Each step on Ethernet keeps it.** -/
theorem ToldListed.step {q q' : _root_.Link.Calls.State} {e : Ev} (was : ToldListed c.maxOwedUp q.nd) (ethernet : c.bareIp = false)
    (step : Step c q e q') : ToldListed c.maxOwedUp q'.nd := by
  by_cases up : ∃ u chosen, e = .up u chosen
  · obtain ⟨u, chosen, rfl⟩ := up
    obtain ⟨post, owed, after⟩ := step
    dsimp only at after
    split at after
    · obtain ⟨default, rfl⟩ := after
      dsimp only
      split
      next told => exact fun r is => .inl ((told.trans is ▸ default).1)
      · unfold NdState.tell
        split
        next full => exact fun r is => .inr ⟨Option.some.inj is.symm, full⟩
        · exact fun r (is : chosen = some r) => .inl (is ▸ default).1
    next room =>
      subst after
      refine fun r is => (was r is).imp_right (And.imp_right fun full => ?_)
      have not_full : c.maxOwedUp ≠ some q.nd.owedUp.length := fun at_ => room ⟨ethernet, at_⟩
      revert full not_full
      cases c.maxOwedUp with
      | none => simp
      | some cap => simp [owed]; omega
  · exact was.tells (step_moves step fun u chosen is => up ⟨u, chosen, is⟩).tells

end LinkLayerNdRecv
