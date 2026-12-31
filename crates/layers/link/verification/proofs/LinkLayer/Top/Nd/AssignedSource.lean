import LinkLayer.Lemmas.Nd.Owned

/-! # The station's IPv6 source address -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `Nd::assigned_source` answers one of the station's own unicast addresses that has passed its duplicate
test, or 0 when none has, while the own addresses fit their four places. -/
theorem nd_assigned_source_spec (n : lm.NdState) (small : n.own_len.val ≤ 4) :
    ∃ source, nd.Nd.assigned_source lm.mem n = ok source ∧
      ((∃ i < n.own_len.val, ∃ own, n.own.val[i]? = some own ∧
          own.state = .Assigned ∧ own.anycast = false ∧ own.address = source) ∨
        (source = 0#u128 ∧ ∀ i < n.own_len.val, ∀ own, n.own.val[i]? = some own →
          ¬ (own.state = .Assigned ∧ own.anycast = false))) :=
  LinkLayerNdCore.assigned_source_first n small

#print axioms nd_assigned_source_spec

end LinkLayerNdBridge
