import UdpLayer.Effect.Unblocked
import UdpLayer.Lemmas.Sim.Deferred

/-! # Told that it may send, UDP has nothing deferred -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- After `unblocked` no datagram waits for the layer below. -/
theorem nothing_deferred {s next : Udp X M P R AD}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok next) :
    next.deferred_at = core.num.U64.MAX := by
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · rw [UdpEffect.unblocked_quiet mem quiet] at run
    obtain rfl := Library.ok_inj run
    exact quiet
  · rw [UdpEffect.unblocked_held mem quiet] at run
    obtain ⟨_, rfl⟩ := UdpLayerSim.clear_deferred_writes run
    rfl

#print axioms nothing_deferred

end UdpLayerTop
