import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth

/-! The translated transport operation `prepare_udp_eth` has the exact result
characterized by `prepare_udp_eth_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem prepare_udp_eth_eq
  {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
  : Type _} {Clause0_Addresses : Type _} (fictionet_layer_udpmemoryMemoryInst :
  fictionet_layer_udp.memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (self : Stack R MB)
  (udp : fictionet_layer_udp.Udp M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) :
    tx.Stack.prepare_udp_eth fictionet_layer_udpmemoryMemoryInst self udp =
  (do
      let (o, udp1) ←
        fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          fictionet_layer_udpmemoryMemoryInst udp self.last_now
      match o with
      | none =>
        tx.Stack.prepare_udp_after_link_failure fictionet_layer_udpmemoryMemoryInst
          self udp1 self.last_now
      | some unit =>
        tx.Stack.prepare_udp_eth_unit fictionet_layer_udpmemoryMemoryInst self udp1
          self.last_now unit) := by
  rfl

end StackEffect.Tx
