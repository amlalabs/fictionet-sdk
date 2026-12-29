import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_lower_wake

open Aeneas Aeneas.Std Result ControlFlow Error
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

theorem lower_wake_eq (self : stackOn! lm im) :
    Stack.lower_wake lm.mem im.mem self = (
  do
    let a ←
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        lm.mem
        self.link
    let b ←
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
        (im.mem)
        self.ip
    if a < b
    then ok a
    else ok b) := by
  rfl

end StackEffect
