import FictionetStack.Groups.tx_Stack_tcp_unsent

/-! The translated transport operation `tcp_unsent` has the exact result
characterized by `tcp_unsent_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem tcp_unsent_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (fictionet_layer_tcpmemoryMemoryInst :
  fictionet_layer_tcp.memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (self : Stack R MB)
  (tcp : fictionet_layer_tcp.Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (now : Std.U64)
  (why : fictionet_interface_datagrams.SendRefusal)
  (destination : fictionet_core.addresses.Address) :
    tx.Stack.tcp_unsent fictionet_layer_tcpmemoryMemoryInst self tcp now why destination =
  (do
      let b ←
        match why with
        | fictionet_interface_datagrams.SendRefusal.Arguments => ok false
        | fictionet_interface_datagrams.SendRefusal.NoRoute => ok false
        | fictionet_interface_datagrams.SendRefusal.TooLarge => ok true
        | fictionet_interface_datagrams.SendRefusal.LocalNetwork => ok false
      if b
      then
        let i ← Stack.path_mtu self destination
        fictionet_layer_tcp.Tcp.too_large_chosen
          fictionet_layer_tcpmemoryMemoryInst tcp now i
      else
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
          fictionet_layer_tcpmemoryMemoryInst tcp now why) := by
  rfl

end StackEffect.Tx
