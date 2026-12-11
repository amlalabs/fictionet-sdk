import FictionetStack.Groups.tx_Stack_prepare_udp_ip

/-! The translated transport operation `prepare_udp_ip` has the exact result
characterized by `prepare_udp_ip_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem prepare_udp_ip_eq
  {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
  : Type _} {Clause0_Addresses : Type _} (fictionet_layer_udpmemoryMemoryInst :
  fictionet_layer_udp.memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (self : Stack R MB)
  (udp : fictionet_layer_udp.Udp M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) :
    tx.Stack.prepare_udp_ip fictionet_layer_udpmemoryMemoryInst self udp =
  (do
      let (o, udp1) ←
        fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          fictionet_layer_udpmemoryMemoryInst udp self.last_now
      match o with
      | none => ok (tx.UdpIpStep.None, self, udp1)
      | some unit =>
        let s ← tx.Stack.tx_ip_header self unit.requested
        match s with
        | fictionet_core.layer.Sending.Now ip_hdr =>
          let i ← ip_hdr.len + unit.len
          ok (tx.UdpIpStep.Emit
            { hdr_len := ip_hdr.len, total := i, request := unit.requested }, self,
            udp1)
        | fictionet_core.layer.Sending.Later =>
          let i ←
            fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
              (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
              self.ip self.last_now unit.requested
          let udp2 ←
            fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
              fictionet_layer_udpmemoryMemoryInst udp1 self.last_now
          ok (tx.UdpIpStep.None, { self with ip := i }, udp2)
        | fictionet_core.layer.Sending.Never why =>
          let udp2 ←
            fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
              fictionet_layer_udpmemoryMemoryInst udp1 self.last_now why
          let udp3 ←
            tx.drain_udp_pulls fictionet_layer_udpmemoryMemoryInst udp2
              self.last_now
          ok (tx.UdpIpStep.Retry, self, udp3)) := by
  rfl

end StackEffect.Tx
