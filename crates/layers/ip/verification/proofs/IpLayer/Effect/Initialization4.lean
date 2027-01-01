import FictionetLayerIp

/-! # `initialization4`, the one place proofs read it

`initialization4` says whether an IPv4 send is the DHCP broadcast an
initializing host sends: marked initializing, UDP, from `0.0.0.0` to
`255.255.255.255`.

`initialization4_eq` states the answer as `initializing4`. It is the only
proof that unfolds `initialization4`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- Whether `send`, from `source` to `destination`, is an initializing host's broadcast. -/
def initializing4 (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (source destination : U32) :
    Bool :=
  send.initializing && decide (send.protocol = UDP) && decide (source = 0#u32) &&
    decide (destination = core.num.U32.MAX)

theorem initialization4_eq (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (source destination : U32) :
    initialization4 send source destination = ok (initializing4 send source destination) := by
  unfold initialization4 initializing4
  rfl

end IpEffect
