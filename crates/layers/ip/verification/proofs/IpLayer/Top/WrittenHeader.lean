import FictionetInterfaceDatagrams
import FictionetLayerIp.Groups.options4_take_in
import FictionetProtoIp

/-! # The IPv4 header that IP writes, with the options that a transport put in front of its datagram -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

/-- What IP makes of the packet `plain`, whose header it has just written: options that a transport put in front of its
datagram go into the header. -/
def withOptions (options : fictionet_interface_datagrams.Leading) (plain : Slice U8) (now : U64) : Result (Slice U8) :=
  if options.len = 0#u8 then ok plain else options4.take_in plain (UScalar.cast .Usize options.len) now

/-- IP writes the header `o` into `out`, takes the options in at `now`, and has `out'`. -/
def Ipv4Written (options : fictionet_interface_datagrams.Leading) (now : U64) (o : fictionet_proto_ip.ipv4.Outgoing)
    (out out' : Slice U8) : Prop :=
  ∃ plain, fictionet_proto_ip.ipv4.write out o = ok (true, plain) ∧ withOptions options plain now = ok out'

end IpLayerTop
