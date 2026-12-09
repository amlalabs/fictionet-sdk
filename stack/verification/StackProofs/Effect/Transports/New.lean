import FictionetStack.Groups.upper_Transports

/-! The transport constructor returns the supplied components. `new_eq` is
its defining proof. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Transports

variable {TM UM B R W O M P U A : Type}

theorem new_eq
    (tmem : fictionet_layer_tcp.memory.Memory TM B R W O)
    (umem : fictionet_layer_udp.memory.Memory UM M P U A)
    (tcp : fictionet_layer_tcp.Tcp TM B R W O)
    (udp : fictionet_layer_udp.Udp UM M P U A) (mtu : U32) :
    upper.Transports.new tmem umem tcp udp mtu =
      ok { tcp := tcp, udp := udp, device_ip_mtu := mtu, too_big := none } := by
  rfl

end StackEffect.Transports
