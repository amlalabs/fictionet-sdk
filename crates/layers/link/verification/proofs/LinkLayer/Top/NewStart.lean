import LinkLayer.Effect.New
import RfcFormLinkCalls.Memory

/-! # The device and the clock of a new link -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {config : memory.Config} {arenas : lm.Arenas} {medium : Medium}
  {address : Std.Array U8 6#usize} {sources : Sources} {deviceMtu : U32} {s : lm.State}

/-- A link is made only for a device whose MTU is 68 to 65535 octets. -/
theorem link_new_mtu (made : Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s)) :
    68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535 :=
  match LinkEffect.link_new_to_run _ _ _ _ _ _ _ _ made with
  | .created (mtuMin := least) (mtuLe := most) .. => ⟨least, most⟩

/-- A new link starts at time 0. -/
theorem link_new_now (made : Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s)) :
    s.now = 0#u64 :=
  match LinkEffect.link_new_to_run _ _ _ _ _ _ _ _ made with
  | .created (fields := fields) .. => fields.nowEq

end LinkLayerTop
