import FictionetStack.Groups.tx_Stack_ip_head_waits_on_link

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem lower_wake_eq (self : Stack R MB) :
    Stack.lower_wake self = (
  do
    let a ←
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        self.link
    let b ←
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        self.ip
    let b1 ←
      if b = 0#u64
      then
        do
        let b2 ← tx.Stack.ip_head_waits_on_link self
        if b2
        then
          let rw ←
            fictionet_layer_ip.reasm.Reassembly.wake
              (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
              self.ip.reasm
          let b3 ← if self.ip.host.want_wake < rw
            then ok self.ip.host.want_wake
            else ok rw
          let ident ← fictionet_layer_ip.Host.identification_wake
            (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
            self.ip.host
          if ident < b3 then ok ident else ok b3
        else ok b
      else ok b
    if a < b1
    then ok a
    else ok b1) := by
  rfl

end StackEffect
