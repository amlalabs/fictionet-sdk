import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Effect.Tcp.MappedSource

/-! # The native source test is the host form's

`mapped_source` (`TcpEffect.mappedOf`) of the network of a segment says what
`HostForm.mappedSource` says of the source address IP gave with it. -/

open fictionet_layer_tcp
open Aeneas.Std.Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveBase

theorem mappedSource_of_network {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} (network : network_of src dst = ok (some net)) :
    mappedSource (tcpToAddr src) = TcpEffect.mappedOf net := by
  rw [← netOf_source_of_network network]
  cases net with
  | V4 _ _ => rfl
  | V6 source destination =>
    simp only [netOf, Network.localAddress, mappedSource, TcpEffect.mappedOf,
      Nat.shiftRight_eq_div_pow]
    rfl

end TcpLayerTopHandshakeArriveBase
