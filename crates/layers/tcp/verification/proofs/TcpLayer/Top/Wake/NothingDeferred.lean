import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.LayerUnblocked
import Library

/-! # Told that it may send, TCP has nothing deferred -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTop

variable {M Buf Runs Rows Owed : Type} {mem : memory.Memory M Buf Runs Rows Owed}

/-- After `unblocked` no segment waits for the layer below. -/
theorem nothing_deferred {t next : Tcp M Buf Runs Rows Owed}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem t = ok next) :
    next.deferred_mask = 0#u8 := by
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  split at run
  · rw [TcpEffect.Tcp.clear_deferred_eq] at run
    obtain ⟨rows, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run; rfl
    · obtain rfl := Library.ok_inj run; rfl
  · next none_ =>
    obtain rfl := Library.ok_inj run
    exact UScalar.eq_of_val_eq (by simpa using none_)

#print axioms nothing_deferred

end TcpLayerTop
