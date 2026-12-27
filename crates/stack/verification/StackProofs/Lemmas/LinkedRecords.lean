import LayerJoin.ChainIngress

/-! # A record offered to a layer from below is one the layer below it handed up -/

open Machines.Calls

set_option autoImplicit false

namespace StackJoinParts

variable {Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N : Type}

/-- Between two linked layers, a record that came to the upper one, taken or refused, is one the
lower one handed up. -/
theorem handed_up_of_came {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)}
    (linked : LinkedRecords h₁ h₂) {x : Ab} (offered : .record x ∈ came h₂) : Ev.up (.record x) ∈ h₁ := by
  have up : (Told.record x : Told Ab A N) ∈ ups h₁ := by
    rw [linked.up]
    exact List.mem_map.mpr ⟨_, offered, rfl⟩
  obtain ⟨e, mem, is⟩ := List.mem_filterMap.mp up
  cases e <;> simp only [Ev.asUp, Option.some.injEq, reduceCtorEq] at is
  exact is ▸ mem

/-- What arrived was offered. -/
theorem came_of_arrivals {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b : Bl} (here : b ∈ arrivals h) :
    .record b ∈ came h := by
  obtain ⟨e, inside, is⟩ := List.mem_filterMap.mp here
  exact List.mem_filterMap.mpr ⟨e, inside, by cases e <;> simp_all [Ev.asArrival]⟩

end StackJoinParts

#print axioms StackJoinParts.handed_up_of_came
