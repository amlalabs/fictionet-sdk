import FictionetLayerUdp.Groups.WaitV6
import UdpLayer.Record.Build.ReceivePort
import FictionetLayerUdp.Groups.Socket_receive_port

/-! # `Socket.receive_port`, the one place proofs read it

`Socket.receive_port` returns the socket's receive-port summary: its local
address, bound port, and connected remote endpoint.

`socket_receive_port_eq` states its exact result. This is the only file that
unfolds `Socket.receive_port`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- `Socket.receive_port` always returns the socket's `ReceivePort` record. -/
theorem socket_receive_port_eq {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
    (self : Socket M P) :
    Socket.receive_port refM mutM refP mutP self =
      ok (UdpBuild.receivePort self.port (address := self.address) (remote := self.remote)) := by
  unfold Socket.receive_port
  rfl

end UdpEffect
