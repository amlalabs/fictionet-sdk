import FictionetLayerUdp.Groups.connected_ConnectedUdp_new
import UdpLayer.Top.HostAddress

/-! # The bindings `ConnectedUdp::new` makes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected

set_option autoImplicit false

namespace UdpLayerRfc

/-- `ConnectedUdp::new` makes a binding with these ends. No call changes them. -/
def Made (binding : ConnectedUdp) : Prop :=
  ∃ limit made, ConnectedUdp.new binding.local binding.remote binding.inner_source
    binding.inner_destination binding.protocol limit = ok (some made)

/-- The binding as a receive port (RFC 768 User Interface): its local UDP
endpoint, taking datagrams from its remote one alone. -/
def receivePortOf (binding : ConnectedUdp) : Udp.Host.ReceivePort where
  address := some (toAddress binding.local.address)
  port := binding.local.port.val
  remote := some (toAddress binding.remote.address, binding.remote.port.val)

end UdpLayerRfc
