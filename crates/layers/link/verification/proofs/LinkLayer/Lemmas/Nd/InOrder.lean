import LinkLayer.Lemmas.Nd.Moves

/-! # The router IP was told of last is the one in the last parameters

`InOrder ups n`: with `ups` the notices IP took, in order, and then those that `n` owes it, the last parameters name the router
that `n` holds IP to be told of, or parameters wait for a place. Each step of Link keeps it (`InOrder.step`). -/

open Machines
open _root_.Link.Calls (NdState Up Ev Step parametersUntold)

set_option autoImplicit false

namespace LinkLayerNdRecv

/-- The router in the last parameters among the notices. -/
def lastRouter (ups : List Up) : Option (List UInt8) := (parametersIn ups).getLast?.bind (·.router)

/-- The last parameters handed up or owed name the router that IP was told of, unless they wait for a place. -/
def InOrder (ups : List Up) (n : NdState) : Prop :=
  n.routerTold = some parametersUntold ∨ lastRouter (ups ++ n.owedUp) = n.routerTold.map (·.toList)

variable {c : _root_.Link.Calls.Config} {cap : Option Nat} {ups : List Up} {n n₁ n₂ : NdState}

theorem InOrder.tells (was : InOrder ups n₁) (tells : Tells cap n₁ n₂) : InOrder ups n₂ := by
  obtain ⟨more, no, ⟨owed, told, -⟩ | ⟨-, told, -⟩ | ⟨p, owed, names, -⟩⟩ := tells
  · refine was.imp told.trans fun last => ?_
    rw [told, ← last, owed]
    simp_all [lastRouter, parametersIn, List.filterMap_append]
  · exact .inl told
  · refine .inr ?_
    rw [owed, ← names]
    simp [lastRouter, parametersIn, List.filterMap_append]

/-- Notices without parameters change nothing. -/
theorem InOrder.more {more : List Up} (was : InOrder ups n) (no : parametersIn more = []) : InOrder (ups ++ more) n := by
  refine was.imp_right fun last => ?_
  simp_all [lastRouter, parametersIn, List.filterMap_append]

/-- **Each step of Link keeps the order**, as the first notice owed goes up first. -/
theorem InOrder.step {q q' : _root_.Link.Calls.State} {e : Ev} (was : InOrder ups q.nd) (step : Step c q e q') :
    InOrder (ups ++ (_root_.Link.Calls.rfc c).up e) q'.nd := by
  by_cases up : ∃ u chosen, e = .up u chosen
  · obtain ⟨u, chosen, rfl⟩ := up
    obtain ⟨post, owed, after⟩ := step
    have popped : InOrder (ups ++ [u]) { q.nd with owedUp := post } := was.imp_right fun last => by simpa [owed] using last
    change InOrder (ups ++ [u]) _
    dsimp only at after
    split at after
    · obtain ⟨default, rfl⟩ := after
      dsimp only
      split
      exacts [popped, popped.tells (tell_tells (cap := c.maxOwedUp) default)]
    · exact after ▸ popped
  · refine (was.tells (step_moves step fun u chosen is => up ⟨u, chosen, is⟩).tells).more ?_
    cases e with
    | up u chosen => exact absurd ⟨u, chosen, rfl⟩ up
    | station e =>
      cases e with
      | ip _ _ out => cases out <;> rfl
      | _ => rfl
    | nd _ _ _ _ _ out | bareIpIn _ out => cases out <;> rfl
    | _ => rfl

end LinkLayerNdRecv
