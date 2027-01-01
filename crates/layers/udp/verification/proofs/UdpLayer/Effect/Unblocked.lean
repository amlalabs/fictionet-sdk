import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_unblocked
import Library

/-! # Effect of UDP's `Layer::unblocked`

It clears the deferrals when any is set. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD) {s : Udp X M P R AD}

/-- With no deferral set nothing changes. -/
theorem unblocked_quiet (quiet : s.deferred_at = core.num.U64.MAX) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok s := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked
  simp [quiet]

/-- With one set it is `clear_deferred`. -/
theorem unblocked_held (held : s.deferred_at ≠ core.num.U64.MAX) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = Udp.clear_deferred mem s := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked
  simp [held]

end UdpEffect
