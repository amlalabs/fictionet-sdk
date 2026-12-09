import FictionetStack.Groups.upper_Transports

/-! The transport adapter forwards a link notification to both components.
`link_resolved_eq` is its defining proof. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Transports

variable {TM UM B R W O M P U A : Type}

theorem link_resolved_eq
    (tmem : fictionet_layer_tcp.memory.Memory TM B R W O)
    (umem : fictionet_layer_udp.memory.Memory UM M P U A)
    (self : upper.Transports TM UM B R W O M P U A) :
    upper.Transports.Insts.Fictionet_stackUpper.link_resolved tmem umem self =
      (do
        let tcp ← fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
          tmem self.tcp
        let udp ← fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
          umem self.udp
        ok { self with tcp := tcp, udp := udp }) := by
  rfl

end StackEffect.Transports
