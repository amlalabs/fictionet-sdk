import LinkLayer.Step.Called
import LinkLayer.Top.Constants

/-! # The tables of a link that calls lead to -/

open Aeneas.Std fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {config : memory.Config} {defers : Prop} {s : lm.State}

/-- A link keeps the room for directed broadcasts it was made with, and holds no more of them than that. -/
theorem LinkCalled.places (called : LinkCalled config defers s) :
    s.broadcasts_capacity = config.addresses ∧ s.broadcasts_len.val ≤ min config.addresses.val 4 :=
  called.ready.2.2.2.2.imp_right And.left

/-- A link of the default configuration has room for a notice to IP. -/
theorem LinkCalled.notices (called : LinkCalled .DEFAULT defers s) : 0 < s.upward_notices.val := by
  rw [called.ready.2.2.2.2.2.2]; exact LinkConstants.default_notices

/-- That is room for 16. -/
theorem LinkCalled.notices_val (called : LinkCalled .DEFAULT defers s) : s.upward_notices.val = 16 := by
  rw [called.ready.2.2.2.2.2.2]; exact LinkConstants.default_notices_val

/-- A link on Ethernet sends one probe for an address (RFC 4862 5.1, DupAddrDetectTransmits). -/
theorem LinkCalled.probes (called : LinkCalled config defers s) : s.nd.dad_transmits = 1#u8 :=
  called.ready.1.dad_transmits

/-- The table of IPv6 addresses has four rows. -/
theorem LinkCalled.own_len (called : LinkCalled config defers s) : s.nd.own_len.val ≤ 4 :=
  called.ready.1.own_len

/-- No two of its rows have one address. -/
theorem LinkCalled.own_distinct (called : LinkCalled config defers s) :
    ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup :=
  called.ready.1.own_distinct

#print axioms LinkCalled.places
#print axioms LinkCalled.own_len
#print axioms LinkCalled.own_distinct

end LinkLayerTop
