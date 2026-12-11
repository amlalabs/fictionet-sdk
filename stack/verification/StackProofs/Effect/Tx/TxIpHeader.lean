import FictionetStack.Groups.tx_Stack_tx_ip_header

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem tx_ip_header_eq
  (self : Stack R MB) (request : fictionet_interface_datagrams.IpSend Std.U32 Unit) :
    tx.Stack.tx_ip_header self request = (do
  let carried ←
    fictionet_layer_link.Link.supports_family
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      self.link request.destination
  let answer ←
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      self.ip { request with options := () }
  if carried
  then ok answer
  else
    let b ←
      match answer with
      | fictionet_core.layer.Sending.Now _ => ok true
      | fictionet_core.layer.Sending.Later => ok false
      | fictionet_core.layer.Sending.Never _ => ok false
    if b
    then
      ok (fictionet_core.layer.Sending.Never
        fictionet_interface_datagrams.SendRefusal.LocalNetwork)
    else ok answer
  ) := by
  rfl

end StackEffect.Tx
