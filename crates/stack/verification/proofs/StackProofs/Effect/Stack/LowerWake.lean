import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_lower_wake

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {R MB : Usize}

theorem lower_wake_eq (self : stackOn! lm R MB) :
    Stack.lower_wake lm.mem self = (
  do
    let a ←
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        lm.mem
        self.link
    let b ←
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        self.ip
    if a < b
    then ok a
    else ok b) := by
  rfl

end StackEffect
