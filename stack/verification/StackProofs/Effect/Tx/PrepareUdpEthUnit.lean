import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth

/-! The translated transport operation `prepare_udp_eth_unit` has the exact result
characterized by `prepare_udp_eth_unit_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem prepare_udp_eth_unit_eq
  {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
  : Type _} {Clause0_Addresses : Type _} (fictionet_layer_udpmemoryMemoryInst :
  fictionet_layer_udp.memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (self : Stack R MB)
  (udp : fictionet_layer_udp.Udp M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (now : Std.U64)
  (unit : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend
  Std.U32 Unit)) :
    tx.Stack.prepare_udp_eth_unit fictionet_layer_udpmemoryMemoryInst self udp now unit =
  (do
      let s ←
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          self.ip unit.requested
      match s with
      | fictionet_core.layer.Sending.Now hdr =>
        let (st, l) ←
          fictionet_layer_link.Link.send_to
            fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
            self.link hdr.requested
        match st with
        | fictionet_layer_link.SendTo.Now mac =>
          let hdr_len ← fictionet_layer_link.HEADER + hdr.len
          let total ← hdr_len + unit.len
          if total < fictionet_layer_link.MIN_FRAME
          then
            ok (tx.UdpEthStep.Emit
              {
                hdr_len,
                total,
                frame_len := fictionet_layer_link.MIN_FRAME,
                mac,
                ip_request := unit.requested,
                link_request := hdr.requested
              }, { self with link := l }, udp)
          else
            ok (tx.UdpEthStep.Emit
              {
                hdr_len,
                total,
                frame_len := total,
                mac,
                ip_request := unit.requested,
                link_request := hdr.requested
              }, { self with link := l }, udp)
        | fictionet_layer_link.SendTo.Later =>
          tx.Stack.prepare_udp_unresolved_eth fictionet_layer_udpmemoryMemoryInst
            { self with link := l } udp now hdr.requested
        | fictionet_layer_link.SendTo.Never why =>
          let udp1 ←
            fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
              fictionet_layer_udpmemoryMemoryInst udp now why
          let udp2 ←
            tx.drain_udp_pulls fictionet_layer_udpmemoryMemoryInst udp1 now
          ok (tx.UdpEthStep.Retry, { self with link := l }, udp2)
      | fictionet_core.layer.Sending.Later =>
        let i ←
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
            (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
            self.ip now unit.requested
        let udp1 ←
          fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
            fictionet_layer_udpmemoryMemoryInst udp now
        ok (tx.UdpEthStep.None, { self with ip := i }, udp1)
      | fictionet_core.layer.Sending.Never why =>
        let udp1 ←
          fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
            fictionet_layer_udpmemoryMemoryInst udp now why
        let udp2 ←
          tx.drain_udp_pulls fictionet_layer_udpmemoryMemoryInst udp1 now
        ok (tx.UdpEthStep.Retry, self, udp2)) := by
  rfl

end StackEffect.Tx
