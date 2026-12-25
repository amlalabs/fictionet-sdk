import TcpLayer.Effect.Tcp.LayerUnblocked

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

/-- Unblocking TCP preserves the pending path lesson. -/
theorem unblocked_keeps_too_big {M B Rn Rw O : Type} (mem : memory.Memory M B Rn Rw O)
    {s next : Tcp M B Rn Rw O}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok next) :
    next.too_big = s.too_big := by
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  split at run
  · rw [TcpEffect.Tcp.clear_deferred_eq] at run
    simp only [lift, bind_ok] at run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      rw [← Library.ok_inj run]
    · rw [← Library.ok_inj run]
  · rw [← Library.ok_inj run]

end TcpTop
