module

public import WireProofs.Effect.Network.Take

@[expose] public section

/-! # Taking packets

Re-exports `NetTake.arrive_spec`, `NetTake.Taken`, and `NetTake.take_spec` from
`WireProofs.Effect.Network.Take` along with the pure helper
`length_filterMap_id`.
-/

namespace NetTake

theorem length_filterMap_id {T : Type} :
    ∀ l : List (Option T), (∀ x ∈ l, x.isSome = true) → (l.filterMap id).length = l.length
  | [], _ => rfl
  | none :: l, h => by have := h none (by simp); simp at this
  | some x :: l, h => by
    rw [List.filterMap_cons_some (f := id) (b := x) rfl, List.length_cons, List.length_cons,
      length_filterMap_id l (fun y hy => h y (by simp [hy]))]

end NetTake
