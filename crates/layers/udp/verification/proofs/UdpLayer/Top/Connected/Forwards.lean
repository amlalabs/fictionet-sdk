import FictionetInterfaceDatagrams.Groups.IpSend
import FictionetInterfaceDatagrams.Groups.Leading
import FictionetLayerUdp.Groups.connected_ConnectedUdp

/-! # The sends that `ConnectedUdp` forwards -/

open Aeneas Aeneas.Std
open fictionet_layer_udp fictionet_layer_udp.connected
open fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpLayerRfc

/-- `request` is one the binding carries: of its protocol, between its logical
endpoints, with nothing asked that a UDP datagram inside IP cannot keep, and
short enough for the carrying service and for the 16-bit Length (RFC 768). -/
structure Forwards (binding : ConnectedUdp) (request : IpSend U32 fictionet_interface_datagrams.Leading) : Prop where
  protocol : request.protocol = binding.protocol
  source : request.source = binding.inner_source
  destination : request.destination = binding.inner_destination
  addressed : request.initializing = false
  unlimited : request.receiver_limit = none
  hops : request.hop_limit ≠ some 0#u8
  uncongested : request.tos &&& 3#u8 ≠ 3#u8
  whole : request.df_mode ≠ .Dont
  carries : 8 ≤ binding.outer_limit.val
  fits : request.payload.val ≤ min (binding.outer_limit.val - 8) 65527

/-- What the binding asks of IP for `request`, in `octets` octets, its IP options among them as they are asked for. -/
def carried (binding : ConnectedUdp) (request : IpSend U32 fictionet_interface_datagrams.Leading) (octets : U32) :
    IpSend U32 fictionet_interface_datagrams.Leading :=
  { request with
    source := binding.local.address
    destination := binding.remote.address
    protocol := 17#u8
    df_mode := .Do
    payload := octets
    receiver_limit := none }

end UdpLayerRfc
