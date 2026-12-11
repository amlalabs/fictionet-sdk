import FictionetStack.Groups.tx_Stack_defer_tcp_eth

/-! The translated transport operation `prepare_tcp_eth` has the exact result
characterized by `prepare_tcp_eth_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem prepare_tcp_eth_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (fictionet_layer_tcpmemoryMemoryInst :
  fictionet_layer_tcp.memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (self : Stack R MB)
  (tcp : fictionet_layer_tcp.Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) :
    tx.Stack.prepare_tcp_eth fictionet_layer_tcpmemoryMemoryInst self tcp =
  (do
      let (o, tcp1) ←
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          fictionet_layer_tcpmemoryMemoryInst tcp self.last_now
      match o with
      | none => ok (tx.TcpEthStep.None, self, tcp1)
      | some unit =>
        let s ← tx.Stack.tx_ip_header self unit.requested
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
              ok (tx.TcpEthStep.Emit
                {
                  hdr_len,
                  total,
                  frame_len := fictionet_layer_link.MIN_FRAME,
                  mac,
                  ip_request := unit.requested,
                  link_request := hdr.requested
                }, { self with link := l }, tcp1)
            else
              ok (tx.TcpEthStep.Emit
                {
                  hdr_len,
                  total,
                  frame_len := total,
                  mac,
                  ip_request := unit.requested,
                  link_request := hdr.requested
                }, { self with link := l }, tcp1)
          | fictionet_layer_link.SendTo.Later =>
            let l1 ←
              fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
                fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                l self.last_now hdr.requested
            let (b, self1, tcp2) ←
              tx.Stack.defer_tcp_eth fictionet_layer_tcpmemoryMemoryInst
                { self with link := l1 } tcp1 self.last_now
            if b
            then ok (tx.TcpEthStep.DrainLink, self1, tcp2)
            else ok (tx.TcpEthStep.None, self1, tcp2)
          | fictionet_layer_link.SendTo.Never why =>
            let tcp2 ←
              fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
                fictionet_layer_tcpmemoryMemoryInst tcp1 self.last_now why
            ok (tx.TcpEthStep.Retry, { self with link := l }, tcp2)
        | fictionet_core.layer.Sending.Later =>
          let i ←
            fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
              (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
              self.ip self.last_now unit.requested
          let tcp2 ←
            fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
              fictionet_layer_tcpmemoryMemoryInst tcp1 self.last_now
          ok (tx.TcpEthStep.None, { self with ip := i }, tcp2)
        | fictionet_core.layer.Sending.Never why =>
          let tcp2 ←
            tx.Stack.tcp_unsent fictionet_layer_tcpmemoryMemoryInst self tcp1
              self.last_now why unit.requested.destination
          ok (tx.TcpEthStep.Retry, self, tcp2)) := by
  rfl

end StackEffect.Tx
