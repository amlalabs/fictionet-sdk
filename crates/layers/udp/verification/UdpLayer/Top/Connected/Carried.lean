import DatagramsInterface.Effect.ErroredIpv6
import FictionetInterfaceDatagrams
import FictionetLayerUdp.Groups.connected_ConnectedUdp

/-! # An ICMP error, as `ConnectedUdp` hands it to the transport it carries -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp.connected fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpLayerRfc

/-- `up` is `error` whole, read as one about the datagram the binding carried:
of its protocol, between its logical endpoints, behind an IP header and the
eight octets of the UDP header. -/
structure CarriedError (binding : ConnectedUdp) (error up : Errored (Slice U8)) : Prop where
  whole : up = { error with
    quoted_endpoints := up.quoted_endpoints
    quoted_header_len := up.quoted_header_len
    upper := up.upper
    protocol := binding.protocol }
  between : DatagramEndpoints.addresses up.quoted_endpoints =
    ok (binding.inner_source, binding.inner_destination)
  header : up.quoted_header_len.val = min (error.quoted_header_len.val + 8) 65535
  upper : up.upper.val = min (error.upper.val + 8) error.end.val

/-- The path MTU `error` reports: the next-hop MTU of an IPv4 "fragmentation
needed and DF set" (RFC 1191 4) or the MTU of a Packet Too Big (RFC 4443 3.2). -/
def reportedMtu (error : Errored (Slice U8)) : Option Nat :=
  match error.control_endpoints with
  | .V4 _ _ =>
      if error.icmp.kind = 3#u8 ∧ error.icmp.code = 4#u8 then
        some (core.num.U16.from_be_bytes (Array.make 2#usize
          [error.icmp.rest.val.getD 2 0#u8, error.icmp.rest.val.getD 3 0#u8])).val
      else none
  | .V6 _ _ =>
      if error.icmp.kind = 2#u8 then some (core.num.U32.from_be_bytes error.icmp.rest).val
      else none

/-- The most octets UDP may give IP after `error`, when it was `limit`. An MTU
of 0 names none, one below 1280 is discarded over IPv6 (RFC 8201 4), and one
below 68 counts as 68 over IPv4 (RFC 1191 3). -/
def limitAfter (error : Errored (Slice U8)) (limit : Nat) : Nat :=
  match reportedMtu error with
  | none => limit
  | some mtu =>
      if mtu = 0 ∨ (DatagramsEffect.erroredIsIpv6 error = true ∧ mtu < 1280) then limit
      else min limit (max mtu 68 - error.quoted_header_len.val)

/-- `after` is the binding with the path `error` reports: its limit lowered, and
the MTU of the path to its remote endpoint kept for IP. -/
structure Learnt (binding after : ConnectedUdp) (error : Errored (Slice U8)) : Prop where
  rest : after = { binding with
    outer_limit := after.outer_limit, outer_lesson := after.outer_lesson }
  limit : after.outer_limit.val = limitAfter error binding.outer_limit.val
  lesson : after.outer_lesson.map (fun report => (report.destination, report.mtu.val)) =
    (reportedMtu error).map (fun mtu => (binding.remote.address, mtu))

end UdpLayerRfc
