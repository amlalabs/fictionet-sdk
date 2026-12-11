import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth

/-! The translated transport operation `prepare_udp_unresolved_eth` has the exact result
characterized by `prepare_udp_unresolved_eth_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem prepare_udp_unresolved_eth_eq
  {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
  : Type _} {Clause0_Addresses : Type _} (fictionet_layer_udpmemoryMemoryInst :
  fictionet_layer_udp.memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (self : Stack R MB)
  (udp : fictionet_layer_udp.Udp M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (now : Std.U64)
  (request : fictionet_interface_packets.Frame Std.U32) :
    tx.Stack.prepare_udp_unresolved_eth fictionet_layer_udpmemoryMemoryInst self udp now request =
  (do
      let l ←
        fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          self.link now request
      let self1 ← Stack.sync_link_due { self with link := l }
      let udp1 ←
        fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
          fictionet_layer_udpmemoryMemoryInst udp now
      if (udp.chosen != core.num.Usize.MAX) || (self1.link.owed_len > 0#usize)
      then ok (tx.UdpEthStep.DrainLink, self1, udp1)
      else ok (tx.UdpEthStep.None, self1, udp1)) := by
  rfl

end StackEffect.Tx
