import LinkLayer.Inv.State.Memory

/-! # Router Solicitations on a host interface -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

/-- The host dispatch leaves the cache alone even before using the fact
that a host decoder discards Router Solicitations. -/
theorem ignores_router_solicitation {lm : _root_.Link.Calls.LinkMemory} (s : lm.State) (t : U64)
    (src : U128) (mac : Option (Std.Array U8 6#usize)) :
    discovery.Link.router_solicited lm.mem s t src mac = ok s := by
  unfold discovery.Link.router_solicited
  rw [host_bind, ite_eq_left (by simp)]

end LinkLayerState
