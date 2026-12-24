import UdpLayer.Lemmas.NoHangs.Measure

/-! # What UDP has to send yet at one time, as a number -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerNoHangs

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM Meta Payload UdpRows Addresses : Type}

/-- Same-clock UDP egress work from `UdpLayerTop.udp_no_hangs` at fixed clock
`tick = stack.last_now` and row count `n`. -/
noncomputable def udpEgressWork
    (mem : memory.Memory UM Meta Payload UdpRows Addresses)
    (n : Usize) (tick : U64)
    (u : Udp UM Meta Payload UdpRows Addresses) : Nat :=
  (n.val + 1) * (2 * burst mem n u + errs u) + free mem n tick u

end StackGlue.Poll
