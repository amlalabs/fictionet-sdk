import Ip.Spec.ProtoSpec

/-! # Named views of `rfc/ip` ICMP replies

Views of `EchoReplyFor`, `TimestampReplyFor`, `Icmp6EchoReplyFor`,
`Icmp6ReportFor` and `Ipv4AcquiringTakes`. Each view is a structure with one
named field per conjunct of the spec's definition, in the spec's order and
with the spec's text, and the two theorems between them; proofs read the facts
by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip

/-- The facts of `EchoReplyFor` (RFC 792, RFC 1122 3.2.2.6), with its witnesses, by name. -/
structure EchoReplyForFields (specific : BitVec 32) (emtuS : Option Nat) (req : Ipv4Datagram)
    (out : Ipv4Datagram) : Type where
  encodes : (∃ b, Ipv4Encodes out b)
  whole : Ipv4Whole out
  ttl_pos : out.header.ttl.toNat > 0
  req_src_not_this_network : ¬ v4IsThisNetwork req.header.src
  dst_not_this_network : ¬ v4IsThisNetwork out.header.dst
  dst_not_loopback : ¬ v4IsLoopback out.header.dst
  dst_not_limited_broadcast : ¬ v4IsLimitedBroadcast out.header.dst
  dst_not_multicast : ¬ v4IsMulticast out.header.dst
  dst_not_class_e : ¬ v4IsClassE out.header.dst
  c : BitVec 8
  id : BitVec 16
  sq : BitVec 16
  data : Bytes
  data' : Bytes
  request : icmp4Meaning req.payload = some (.echo c id sq data)
  src_specific : out.header.src = specific
  protocol_icmp : out.header.protocol.toNat = 1
  payload_encodes : Icmp4Encodes (.echoReply 0 id sq data') out.payload
  data_fits : (match emtuS with
                   | none => data' = data
                   | some n =>
                     if out.header.ihl.toNat * 4 + 8 + data.length ≤ n then data' = data
                     else data' <+: data ∧ out.header.totalLength.toNat = n)
  return_route : ReturnRouteRule req out

/-- `EchoReplyFor`, read by name. -/
theorem EchoReplyFor.fields {specific : BitVec 32} {emtuS : Option Nat} {req : Ipv4Datagram}
    {out : Ipv4Datagram}
    (hview : EchoReplyFor specific emtuS req out) :
    Nonempty (EchoReplyForFields specific emtuS req out) := by
  obtain ⟨x_encodes, x_whole, x_ttl_pos, x_req_src_not_this_network, x_dst_not_this_network,
      x_dst_not_loopback, x_dst_not_limited_broadcast, x_dst_not_multicast, x_dst_not_class_e, x_c,
      x_id, x_sq, x_data, x_data', x_request, x_src_specific, x_protocol_icmp, x_payload_encodes,
      x_data_fits, x_return_route⟩ := hview
  exact ⟨{
    encodes := x_encodes
    whole := x_whole
    ttl_pos := x_ttl_pos
    req_src_not_this_network := x_req_src_not_this_network
    dst_not_this_network := x_dst_not_this_network
    dst_not_loopback := x_dst_not_loopback
    dst_not_limited_broadcast := x_dst_not_limited_broadcast
    dst_not_multicast := x_dst_not_multicast
    dst_not_class_e := x_dst_not_class_e
    c := x_c
    id := x_id
    sq := x_sq
    data := x_data
    data' := x_data'
    request := x_request
    src_specific := x_src_specific
    protocol_icmp := x_protocol_icmp
    payload_encodes := x_payload_encodes
    data_fits := x_data_fits
    return_route := x_return_route }⟩

/-- `EchoReplyFor`, from its named facts. -/
theorem EchoReplyForFields.spec {specific : BitVec 32} {emtuS : Option Nat} {req : Ipv4Datagram}
    {out : Ipv4Datagram}
    (hview : EchoReplyForFields specific emtuS req out) :
    EchoReplyFor specific emtuS req out := by
  obtain ⟨x_encodes, x_whole, x_ttl_pos, x_req_src_not_this_network, x_dst_not_this_network,
      x_dst_not_loopback, x_dst_not_limited_broadcast, x_dst_not_multicast, x_dst_not_class_e, x_c,
      x_id, x_sq, x_data, x_data', x_request, x_src_specific, x_protocol_icmp, x_payload_encodes,
      x_data_fits, x_return_route⟩ := hview
  exact ⟨x_encodes, x_whole, x_ttl_pos, x_req_src_not_this_network, x_dst_not_this_network,
      x_dst_not_loopback, x_dst_not_limited_broadcast, x_dst_not_multicast, x_dst_not_class_e, x_c,
      x_id, x_sq, x_data, x_data', x_request, x_src_specific, x_protocol_icmp, x_payload_encodes,
      x_data_fits, x_return_route⟩

/-- The facts of `TimestampReplyFor` (RFC 792, RFC 1122 3.2.2.8), with its witnesses, by name. -/
structure TimestampReplyForFields (specific : BitVec 32) (receivedAt transmittedAt : Option Nat)
    (receivedClock transmittedClock : Nat) (req : Ipv4Datagram) (out : Ipv4Datagram) : Type where
  encodes : (∃ b, Ipv4Encodes out b)
  whole : Ipv4Whole out
  ttl_pos : out.header.ttl.toNat > 0
  req_src_not_this_network : ¬ v4IsThisNetwork req.header.src
  dst_not_this_network : ¬ v4IsThisNetwork out.header.dst
  dst_not_loopback : ¬ v4IsLoopback out.header.dst
  dst_not_limited_broadcast : ¬ v4IsLimitedBroadcast out.header.dst
  dst_not_multicast : ¬ v4IsMulticast out.header.dst
  dst_not_class_e : ¬ v4IsClassE out.header.dst
  received_standard : StandardTime receivedClock receivedAt
  transmitted_standard : StandardTime transmittedClock transmittedAt
  c : BitVec 8
  id : BitVec 16
  sq : BitVec 16
  o : BitVec 32
  r : BitVec 32
  t : BitVec 32
  request : icmp4Meaning req.payload = some (.timestamp c id sq o r t)
  r' : BitVec 32
  t' : BitVec 32
  received_value : TimestampValue receivedAt r'
  transmitted_value : TimestampValue transmittedAt t'
  src_specific : out.header.src = specific
  return_route : ReturnRouteRule req out
  protocol_icmp : out.header.protocol.toNat = 1
  payload_encodes : Icmp4Encodes (.timestampReply 0 id sq o r' t') out.payload

/-- `TimestampReplyFor`, read by name. -/
theorem TimestampReplyFor.fields {specific : BitVec 32} {receivedAt transmittedAt : Option Nat}
    {receivedClock transmittedClock : Nat} {req : Ipv4Datagram} {out : Ipv4Datagram}
    (hview : TimestampReplyFor specific receivedAt transmittedAt receivedClock transmittedClock req out) :
    Nonempty (TimestampReplyForFields specific receivedAt transmittedAt receivedClock transmittedClock req out) := by
  obtain ⟨x_encodes, x_whole, x_ttl_pos, x_req_src_not_this_network, x_dst_not_this_network,
      x_dst_not_loopback, x_dst_not_limited_broadcast, x_dst_not_multicast, x_dst_not_class_e,
      x_received_standard, x_transmitted_standard, x_c, x_id, x_sq, x_o, x_r, x_t, x_request, x_r',
      x_t', x_received_value, x_transmitted_value, x_src_specific, x_return_route, x_protocol_icmp,
      x_payload_encodes⟩ := hview
  exact ⟨{
    encodes := x_encodes
    whole := x_whole
    ttl_pos := x_ttl_pos
    req_src_not_this_network := x_req_src_not_this_network
    dst_not_this_network := x_dst_not_this_network
    dst_not_loopback := x_dst_not_loopback
    dst_not_limited_broadcast := x_dst_not_limited_broadcast
    dst_not_multicast := x_dst_not_multicast
    dst_not_class_e := x_dst_not_class_e
    received_standard := x_received_standard
    transmitted_standard := x_transmitted_standard
    c := x_c
    id := x_id
    sq := x_sq
    o := x_o
    r := x_r
    t := x_t
    request := x_request
    r' := x_r'
    t' := x_t'
    received_value := x_received_value
    transmitted_value := x_transmitted_value
    src_specific := x_src_specific
    return_route := x_return_route
    protocol_icmp := x_protocol_icmp
    payload_encodes := x_payload_encodes }⟩

/-- `TimestampReplyFor`, from its named facts. -/
theorem TimestampReplyForFields.spec {specific : BitVec 32}
    {receivedAt transmittedAt : Option Nat} {receivedClock transmittedClock : Nat}
    {req : Ipv4Datagram} {out : Ipv4Datagram}
    (hview : TimestampReplyForFields specific receivedAt transmittedAt receivedClock transmittedClock req out) :
    TimestampReplyFor specific receivedAt transmittedAt receivedClock transmittedClock req out := by
  obtain ⟨x_encodes, x_whole, x_ttl_pos, x_req_src_not_this_network, x_dst_not_this_network,
      x_dst_not_loopback, x_dst_not_limited_broadcast, x_dst_not_multicast, x_dst_not_class_e,
      x_received_standard, x_transmitted_standard, x_c, x_id, x_sq, x_o, x_r, x_t, x_request, x_r',
      x_t', x_received_value, x_transmitted_value, x_src_specific, x_return_route, x_protocol_icmp,
      x_payload_encodes⟩ := hview
  exact ⟨x_encodes, x_whole, x_ttl_pos, x_req_src_not_this_network, x_dst_not_this_network,
      x_dst_not_loopback, x_dst_not_limited_broadcast, x_dst_not_multicast, x_dst_not_class_e,
      x_received_standard, x_transmitted_standard, x_c, x_id, x_sq, x_o, x_r, x_t, x_request, x_r',
      x_t', x_received_value, x_transmitted_value, x_src_specific, x_return_route, x_protocol_icmp,
      x_payload_encodes⟩

/-- The facts of `Icmp6EchoReplyFor` (RFC 4443 4.2), by name. -/
structure Icmp6EchoReplyForFields (cfg : Ipv6Config) (n : Ipv6NodeAddresses)
    (reqSrc reqDst : BitVec 128) (req : Bytes) (out : Bytes) (onLoopback : Bool := false)
    (c : BitVec 8) (id : BitVec 16) (sq : BitVec 16) (data : Bytes) : Prop where
  src_specified : reqSrc.toNat ≠ v6Unspecified
  src_not_multicast : v6IsMulticast reqSrc.toNat = false
  src_not_loopback : (onLoopback = false → reqSrc.toNat ≠ v6Loopback)
  request : icmp6Meaning req = some (.echoRequest c id sq data)
  reply_encodes :
    let src := BitVec.ofNat 128 (v6Src out)
    (∃ p off, Ipv6Encodes cfg p out ∧
      Ipv6NodeMaySend n (!onLoopback) p.header ∧
      p.tail = .upper nhIcmpv6 off ∧
      Icmp6Encodes src reqSrc (.echoReply 0 id sq data) p.body)
  dst_eq : BitVec.ofNat 128 (v6Dst out) = reqSrc
  src_for_group :
    let src := BitVec.ofNat 128 (v6Src out)
    ((v6IsMulticast reqDst.toNat = true ∨ n.ownAnycast reqDst) →
       n.ownUnicastOnIface src ∧ n.ownUnicast src ∧ ¬ n.ownAnycast src ∧
       src.toNat ≠ 0 ∧ v6IsMulticast src.toNat = false)
  src_for_unicast :
    let src := BitVec.ofNat 128 (v6Src out)
    (¬ (v6IsMulticast reqDst.toNat = true ∨ n.ownAnycast reqDst) → src = reqDst)

/-- `Icmp6EchoReplyFor`, read by name. -/
theorem Icmp6EchoReplyFor.fields {cfg : Ipv6Config} {n : Ipv6NodeAddresses}
    {reqSrc reqDst : BitVec 128} {req : Bytes} {out : Bytes} {onLoopback : Bool}
    (hview : Icmp6EchoReplyFor cfg n reqSrc reqDst req out onLoopback) :
    ∃ (c : BitVec 8) (id : BitVec 16) (sq : BitVec 16) (data : Bytes),
        Icmp6EchoReplyForFields cfg n reqSrc reqDst req out onLoopback c id sq data := by
  obtain ⟨x_src_specified, x_src_not_multicast, x_src_not_loopback, x_c, x_id, x_sq, x_data,
      x_request, x_reply_encodes, x_dst_eq, x_src_for_group, x_src_for_unicast⟩ := hview
  exact ⟨x_c, x_id, x_sq, x_data, x_src_specified, x_src_not_multicast, x_src_not_loopback,
      x_request, x_reply_encodes, x_dst_eq, x_src_for_group, x_src_for_unicast⟩

/-- `Icmp6EchoReplyFor`, from its named facts. -/
theorem Icmp6EchoReplyForFields.spec {cfg : Ipv6Config} {n : Ipv6NodeAddresses}
    {reqSrc reqDst : BitVec 128} {req : Bytes} {out : Bytes} {onLoopback : Bool} {c : BitVec 8}
    {id : BitVec 16} {sq : BitVec 16} {data : Bytes}
    (hview : Icmp6EchoReplyForFields cfg n reqSrc reqDst req out onLoopback c id sq data) :
    Icmp6EchoReplyFor cfg n reqSrc reqDst req out onLoopback := by
  obtain ⟨x_src_specified, x_src_not_multicast, x_src_not_loopback, x_request, x_reply_encodes,
      x_dst_eq, x_src_for_group, x_src_for_unicast⟩ := hview
  exact ⟨x_src_specified, x_src_not_multicast, x_src_not_loopback, c, id, sq, data, x_request,
      x_reply_encodes, x_dst_eq, x_src_for_group, x_src_for_unicast⟩

/-- The facts of `Icmp6ReportFor` (RFC 4443 2.4, 2.4 (f)), by name. -/
structure Icmp6ReportForFields (cfg : Ipv6Config) (n : Ipv6NodeAddresses) (a : Ipv6Arrival)
    (cause : Icmp6Cause) (required : Prop) (burst perSecond now : Nat) (past : List Nat)
    (report : Option (Bytes × Icmp6Message)) : Prop where
  burst_pos : burst > 0
  per_second_pos : perSecond > 0
  past_le_now : (∀ t ∈ past, t ≤ now)
  rate_ok : Icmp6RateLimited burst perSecond past
  report : match report with
             | some (out, x) =>
               Icmp6RateLimited burst perSecond (past ++ [now]) ∧ Icmp6ErrorResponse cfg n a cause out x
             | none => ¬ required ∨ Icmp6ErrorForbidden a cause.multicastException ∨
               ¬ Icmp6RateLimited burst perSecond (past ++ [now])

/-- `Icmp6ReportFor`, read by name. -/
theorem Icmp6ReportFor.fields {cfg : Ipv6Config} {n : Ipv6NodeAddresses} {a : Ipv6Arrival}
    {cause : Icmp6Cause} {required : Prop} {burst perSecond now : Nat} {past : List Nat}
    {report : Option (Bytes × Icmp6Message)}
    (hview : Icmp6ReportFor cfg n a cause required burst perSecond now past report) :
    Icmp6ReportForFields cfg n a cause required burst perSecond now past report := by
  obtain ⟨x_burst_pos, x_per_second_pos, x_past_le_now, x_rate_ok, x_report⟩ := hview
  exact ⟨x_burst_pos, x_per_second_pos, x_past_le_now, x_rate_ok, x_report⟩

/-- `Icmp6ReportFor`, from its named facts. -/
theorem Icmp6ReportForFields.spec {cfg : Ipv6Config} {n : Ipv6NodeAddresses} {a : Ipv6Arrival}
    {cause : Icmp6Cause} {required : Prop} {burst perSecond now : Nat} {past : List Nat}
    {report : Option (Bytes × Icmp6Message)}
    (hview : Icmp6ReportForFields cfg n a cause required burst perSecond now past report) :
    Icmp6ReportFor cfg n a cause required burst perSecond now past report := by
  obtain ⟨x_burst_pos, x_per_second_pos, x_past_le_now, x_rate_ok, x_report⟩ := hview
  exact ⟨x_burst_pos, x_per_second_pos, x_past_le_now, x_rate_ok, x_report⟩

/-- The facts of `Ipv4AcquiringTakes` (RFC 1122 3.3.6, RFC 2131 4.1), by name. -/
structure Ipv4AcquiringTakesFields (cfg : Ipv4HostConfig) (acquiring linkUnicast : Bool)
    (d : Ipv4Datagram) : Prop where
  acquiring : acquiring = true
  link_unicast : linkUnicast = true
  udp : d.header.protocol.toNat = 17
  mf_clear : d.header.mf = false
  offset_zero : d.header.fragmentOffset.toNat = 0
  not_for_host : ¬ Ipv4DestinedForHost cfg true d.header.dst
  dst_not_this_network : ¬ v4IsThisNetwork d.header.dst
  dst_not_loopback : ¬ v4IsLoopback d.header.dst
  dst_not_multicast : ¬ v4IsMulticast d.header.dst
  dst_not_limited_broadcast : ¬ v4IsLimitedBroadcast d.header.dst
  dst_not_class_e : ¬ v4IsClassE d.header.dst
  src_valid : ¬ Ipv4SourceInvalid cfg true d.header.src

/-- `Ipv4AcquiringTakes`, read by name. -/
theorem Ipv4AcquiringTakes.fields {cfg : Ipv4HostConfig} {acquiring linkUnicast : Bool}
    {d : Ipv4Datagram}
    (hview : Ipv4AcquiringTakes cfg acquiring linkUnicast d) :
    Ipv4AcquiringTakesFields cfg acquiring linkUnicast d := by
  obtain ⟨x_acquiring, x_link_unicast, x_udp, x_mf_clear, x_offset_zero, x_not_for_host,
      x_dst_not_this_network, x_dst_not_loopback, x_dst_not_multicast, x_dst_not_limited_broadcast,
      x_dst_not_class_e, x_src_valid⟩ := hview
  exact ⟨x_acquiring, x_link_unicast, x_udp, x_mf_clear, x_offset_zero, x_not_for_host,
      x_dst_not_this_network, x_dst_not_loopback, x_dst_not_multicast, x_dst_not_limited_broadcast,
      x_dst_not_class_e, x_src_valid⟩

/-- `Ipv4AcquiringTakes`, from its named facts. -/
theorem Ipv4AcquiringTakesFields.spec {cfg : Ipv4HostConfig} {acquiring linkUnicast : Bool}
    {d : Ipv4Datagram}
    (hview : Ipv4AcquiringTakesFields cfg acquiring linkUnicast d) :
    Ipv4AcquiringTakes cfg acquiring linkUnicast d := by
  obtain ⟨x_acquiring, x_link_unicast, x_udp, x_mf_clear, x_offset_zero, x_not_for_host,
      x_dst_not_this_network, x_dst_not_loopback, x_dst_not_multicast, x_dst_not_limited_broadcast,
      x_dst_not_class_e, x_src_valid⟩ := hview
  exact ⟨x_acquiring, x_link_unicast, x_udp, x_mf_clear, x_offset_zero, x_not_for_host,
      x_dst_not_this_network, x_dst_not_loopback, x_dst_not_multicast, x_dst_not_limited_broadcast,
      x_dst_not_class_e, x_src_valid⟩

end FictionetSpec.Ip
