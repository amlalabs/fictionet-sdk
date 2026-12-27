import LinkLayer.Effect.Discovery.PassRouter
import LinkLayer.Effect.Discovery.RoutersChanged
import LinkLayer.Lemmas.Nd.Bridge.Ops.PruneOwed

/-! # What `pass_router` keeps, from any state it runs from

`pass_router` (RFC 4861 section 6.3.6, selection in turn) changes only the
router generation, where selection in turn starts, the router told of and
the notices up: the clock, the timing variables and the Neighbor Cache stay. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerNdBridge

theorem owe_parameters_keeps_cache {s s' : ArrayLink}
    (h : discovery.Link.owe_parameters Mem s = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.cache = s.nd.cache := by
  have kept := LinkEffect.owe_parameters_keeps_parts Mem h
  exact ⟨kept.now, kept.nd_retrans_ms, kept.nd_cache⟩

theorem routers_changed_keeps_cache {s s' : ArrayLink} {count : U64}
    (h : discovery.Link.routers_changed Mem s count = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.cache = s.nd.cache := by
  have kept := LinkEffect.routers_changed_keeps_parts Mem h
  exact ⟨kept.now, kept.nd_retrans_ms, kept.nd_cache⟩

theorem pass_router_keeps_cache {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.pass_router Mem s router = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.cache = s.nd.cache := by
  have kept := LinkEffect.pass_router_keeps_parts Mem h
  exact ⟨kept.now, kept.nd_retrans_ms, kept.nd_cache⟩

end LinkLayerNdBridge
