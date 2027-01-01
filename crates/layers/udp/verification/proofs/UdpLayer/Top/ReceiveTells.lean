import UdpLayer.Effect.SocketReceive

/-! # What the record of a received datagram says

Its two addresses, the port it came from and the length of its data (RFC 768, RFC 1122 4.1.3.5). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

theorem receive_tells {record : fictionet_interface_datagrams_with_ports.Held Usize} {pay : List U8} {m : Meta}
    (tells : HeldTells record pay m) :
    record.datagram.addrs.src = m.remote ∧ record.datagram.src_port.getD 0#u16 = m.port ∧
      record.datagram.addrs.dst = m.local ∧
      record.datagram.data.val = ((octetsOf pay m).drop (optionsOf m).val).length :=
  ⟨tells.src, tells.port, tells.dst, tells.data⟩

end UdpLayerTop
