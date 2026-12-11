import FictionetStack.Groups.tx_Stack_defer_tcp_eth

/-! The translated transport operation `defer_tcp_eth` has the exact result
characterized by `defer_tcp_eth_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem defer_tcp_eth_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (fictionet_layer_tcpmemoryMemoryInst :
  fictionet_layer_tcp.memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (self : Stack R MB)
  (tcp : fictionet_layer_tcp.Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (now : Std.U64) :
    tx.Stack.defer_tcp_eth fictionet_layer_tcpmemoryMemoryInst self tcp now =
  (do
      let self1 ← Stack.sync_link_due self
      let was_row ←
        fictionet_layer_tcp.Tcp.prepared_is_row fictionet_layer_tcpmemoryMemoryInst
          tcp
      let tcp1 ←
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
          fictionet_layer_tcpmemoryMemoryInst tcp now
      ok (was_row || (self1.link.owed_len > 0#usize), self1, tcp1)) := by
  rfl

end StackEffect.Tx
