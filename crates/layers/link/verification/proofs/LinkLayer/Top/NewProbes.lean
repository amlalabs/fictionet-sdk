import LinkLayer.Effect.NdNew
import LinkLayer.Effect.New
import LinkLayer.Inv.State.Memory

/-! # How often a new link probes for an address -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A new link sends one probe for each IPv6 address it tests (RFC 4862 5.1, DupAddrDetectTransmits). -/
theorem link_new_probes_once {config : memory.Config} {arenas : lm.Arenas} {medium : Medium} {address : Std.Array U8 6#usize}
    {sources : Sources} {mtu : U32} {s : lm.State}
    (made : Link.new lm.mem config arenas medium address sources mtu = ok (some s)) : s.nd.dad_transmits = 1#u8 := by
  match link_new_to_run _ _ _ _ _ _ _ _ made with
  | .created (ndCall := ndNew) (fields := fields) .. =>
    obtain ⟨_, nd⟩ := nd_new_to_run _ _ _ _ _ _ _ _ _ ndNew
    rw [fields.ndEq, nd.dadTransmitsEq]
    unfold fictionet_layer_link.nd.DUP_ADDR_DETECT_TRANSMITS
    rfl

end LinkLayerTop
