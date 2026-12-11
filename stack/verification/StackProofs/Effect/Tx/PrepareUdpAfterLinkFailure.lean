import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth

/-! The translated transport operation `prepare_udp_after_link_failure` has the exact result
characterized by `prepare_udp_after_link_failure_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem prepare_udp_after_link_failure_eq
  {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
  : Type _} {Clause0_Addresses : Type _} (fictionet_layer_udpmemoryMemoryInst :
  fictionet_layer_udp.memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (self : Stack R MB)
  (udp : fictionet_layer_udp.Udp M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (now : Std.U64) :
    tx.Stack.prepare_udp_after_link_failure fictionet_layer_udpmemoryMemoryInst self udp now =
  (do
      if self.link_failed
      then
        if udp.deferred_at = core.num.U64.MAX
        then ok (tx.UdpEthStep.None, { self with link_failed := false }, udp)
        else
          let udp1 ←
            fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
              fictionet_layer_udpmemoryMemoryInst udp
          let (o, udp2) ←
            fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              fictionet_layer_udpmemoryMemoryInst udp1 now
          match o with
          | none =>
            ok (tx.UdpEthStep.None, { self with link_failed := false }, udp2)
          | some unit =>
            tx.Stack.prepare_udp_eth_unit fictionet_layer_udpmemoryMemoryInst
              { self with link_failed := false } udp2 now unit
      else ok (tx.UdpEthStep.None, self, udp)) := by
  rfl

end StackEffect.Tx
