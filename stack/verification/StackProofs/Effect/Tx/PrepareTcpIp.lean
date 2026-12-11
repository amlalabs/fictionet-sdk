import FictionetStack.Groups.tx_Stack_tcp_unsent

/-! The translated transport operation `prepare_tcp_ip` has the exact result
characterized by `prepare_tcp_ip_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem prepare_tcp_ip_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (fictionet_layer_tcpmemoryMemoryInst :
  fictionet_layer_tcp.memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (self : Stack R MB)
  (tcp : fictionet_layer_tcp.Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) :
    tx.Stack.prepare_tcp_ip fictionet_layer_tcpmemoryMemoryInst self tcp =
  (do
      let (o, tcp1) ←
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          fictionet_layer_tcpmemoryMemoryInst tcp self.last_now
      match o with
      | none => ok (tx.TcpIpStep.None, self, tcp1)
      | some unit =>
        let s ← tx.Stack.tx_ip_header self unit.requested
        match s with
        | fictionet_core.layer.Sending.Now ip_hdr =>
          let i ← ip_hdr.len + unit.len
          ok (tx.TcpIpStep.Emit
            { hdr_len := ip_hdr.len, total := i, request := unit.requested }, self,
            tcp1)
        | fictionet_core.layer.Sending.Later =>
          let i ←
            fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
              (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
              self.ip self.last_now unit.requested
          let tcp2 ←
            fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
              fictionet_layer_tcpmemoryMemoryInst tcp1 self.last_now
          ok (tx.TcpIpStep.None, { self with ip := i }, tcp2)
        | fictionet_core.layer.Sending.Never why =>
          let tcp2 ←
            tx.Stack.tcp_unsent fictionet_layer_tcpmemoryMemoryInst self tcp1
              self.last_now why unit.requested.destination
          ok (tx.TcpIpStep.Retry, self, tcp2)) := by
  rfl

end StackEffect.Tx
