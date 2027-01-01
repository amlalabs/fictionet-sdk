import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_unblocked
import TcpLayer.Effect.Tcp.ClearDeferred
import Library

/-! # `Tcp::unblocked`, the one place proofs read it

`Tcp.layer_unblocked_eq` states the call as the translation writes it. It is
the only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::unblocked` as the translation writes it. -/
theorem Tcp.layer_unblocked_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked memoryMemoryInst self =
      ((do
      if self.deferred_mask != 0#u8
      then Tcp.clear_deferred memoryMemoryInst self
      else ok self
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

variable {M Bf Rn Rw Ow : Type _} {mem : memory.Memory M Bf Rn Rw Ow} {s free : Tcp M Bf Rn Rw Ow}

/-- Once the layer below lets go nothing is put off, and all but the rows is as it was. -/
theorem Tcp.layer_unblocked_frame
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok free) :
    free = { s with deferred_mask := 0#u8, deferred_at := free.deferred_at, rows := free.rows } := by
  rw [Tcp.layer_unblocked_eq] at run
  split at run
  · rw [Tcp.clear_deferred_eq] at run
    simp only [lift, bind_ok] at run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      rw [← Library.ok_inj run]
    · rw [← Library.ok_inj run]
  · next none_ =>
    have none_ : s.deferred_mask = 0#u8 := UScalar.eq_of_val_eq (by simpa using none_)
    rw [← Library.ok_inj run, ← none_]

theorem Tcp.layer_unblocked_free
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok free) :
    free.deferred_mask = 0#u8 := by
  rw [layer_unblocked_frame run]

end TcpEffect
