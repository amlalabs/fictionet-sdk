import LinkLayer.Lemmas.Nd.Core.PassRouter

/-! # How much the upward queue grows when routers change

`routers_changed` and `pass_router` queue one parameters notice exactly when
they tell IP of a new default router: the queue grows by one exactly when
`router_told` changes, and is kept otherwise. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

/-- `routers_changed` grows the upward queue by one exactly when it tells IP
of a new default router. -/
theorem RoutersChangedPost.len_eq {s after : ArrayLink} {count : U64}
    (post : RoutersChangedPost s count after) :
    after.owed_up_len.val =
      s.owed_up_len.val + (if after.nd.router_told ≠ s.nd.router_told then 1 else 0) := by
  have length := congrArg List.length post.ring
  have told := post.router_told
  by_cases changed : selectedRouter s.nd ≠ s.nd.router_told
  · by_cases room : s.owed_up_len.val < s.upward_notices.val
    · rw [ite_eq_left ⟨changed, room⟩] at told
      have notFull : ¬ s.upward_notices.val ≤ s.owed_up_len.val := by omega
      simp [_root_.Link.Calls.pushOwedUp, ringElems, notFull, changed] at length
      rw [told, ite_eq_left changed, length]
    · rw [ite_eq_right (fun both => room both.2)] at told
      have full : s.upward_notices.val ≤ s.owed_up_len.val := by omega
      simp [_root_.Link.Calls.pushOwedUp, ringElems, full] at length
      rw [told, length]
      simp
  · rw [ite_eq_right (fun both => changed both.1)] at told
    simp [_root_.Link.Calls.pushOwedUp, ringElems, changed] at length
    rw [told, length]
    simp

/-- `pass_router` grows the upward queue by one exactly when it tells IP of a
new default router. -/
theorem PassRouterPost.len_eq {s s' : ArrayLink} {router : U128} (post : PassRouterPost s router s') :
    s'.owed_up_len.val =
      s.owed_up_len.val + (if s'.nd.router_told ≠ s.nd.router_told then 1 else 0) := by
  rcases post.result with ⟨-, same⟩ | ⟨_place, _lt, _found, _before, _nz, _next, _nextVal, changed⟩
  · subst same
    simp
  · exact changed.len_eq

end LinkLayerNdCore
