import IpIcmpResponder
import IpIcmpEncodable
import IpReassembly4

/-!
# Echo replies on the wire

The body comes from the protocol codec used by `encodePendingIcmp`, and
the enclosing datagram is the one constrained by `Emits4` or `Emits6`.
-/

namespace IpSpec.Interface

open FictionetSpec.Ip

/-- The protocol body contract follows from the actual encoding operation. -/
theorem encodeIcmp4_contract (codec : FictionetSpec.Ip.Interface.Codec)
    (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (o : IcmpOutgoing) (x : Icmp4Message) (bytes : List UInt8)
    (message : o.message = .v4 x) (encoded : encodeIcmp codec o = some bytes) :
    Icmp4Encodes x bytes := by
  simp only [encodeIcmp, message] at encoded
  exact contract.sendIcmp4.1 x bytes encoded

/-- IPv6 checks the addresses before invoking the codec's pseudo-header encoder. -/
theorem encodeIcmp6_contract (codec : FictionetSpec.Ip.Interface.Codec)
    (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (o : IcmpOutgoing) (x : Icmp6Message) (bytes : List UInt8)
    (message : o.message = .v6 x) (encoded : encodeIcmp codec o = some bytes) :
    o.source.length = 16 ∧ o.destination.length = 16 ∧
      Icmp6Encodes (addr6 o.source) (addr6 o.destination) x bytes := by
  simp only [encodeIcmp, message] at encoded
  split at encoded
  · rename_i addresses
    obtain ⟨encoded, _⟩ := Option.filter_eq_some_iff.mp encoded
    exact ⟨addresses.1, addresses.2,
      contract.sendIcmp6.1 _ _ _ _ encoded⟩
  · cases encoded

/-- The engine's return-route construction satisfies the protocol relation
for every recorded route, including an incorrectly included initial source. -/
theorem return_route_bytes_sound (source : List UInt8) (length : source.length = 4)
    (kind : UInt8) (recorded : List (BitVec 32)) :
    ∃ dst route, ReturnSourceRoute (addr4 source) recorded dst route ∧
      (returnRouteBytes4 source kind recorded).1 = natBytes 4 dst.toNat ∧
      (returnRouteBytes4 source kind recorded).2 =
        [[kind, UInt8.ofNat (3 + 4 * route.length), 4] ++
          route.flatMap (fun a => natBytes 4 a.toNat)] := by
  let gateways := if recorded.head? = some (addr4 source) then recorded.drop 1 else recorded
  have result : returnRouteBytes4 source kind recorded =
      match gateways.reverse with
      | [] => (source, [[kind, 3, 4]])
      | first :: rest =>
        let data := (rest ++ [addr4 source]).flatMap (fun a => natBytes 4 a.toNat)
        (natBytes 4 first.toNat, [[kind, UInt8.ofNat (3 + data.length), 4] ++ data]) := rfl
  cases reverse : gateways.reverse with
  | nil =>
    refine ⟨addr4 source, [], ?_, ?_, ?_⟩
    · cases recorded <;> simp_all [ReturnSourceRoute, gateways]
    · simpa [result, reverse] using (natBytes_addr4 source length).symm
    · simp [result, reverse]
  | cons first rest =>
    refine ⟨first, rest ++ [addr4 source], ?_, ?_, ?_⟩
    · cases recorded <;> simp_all [ReturnSourceRoute, gateways]
    · simp [result, reverse]
    · have dataLength : ((rest ++ [addr4 source]).flatMap
          (fun a => natBytes 4 a.toNat)).length = 4 * (rest ++ [addr4 source]).length := by
        simp [natBytes, List.length_flatMap, Nat.mul_comm]
        omega
      simp only [result, reverse]
      rw [dataLength]

/-- With an empty options area the engine's IPv4 sender gives the complete
protocol encoder contract, including the canonical generated checksum. -/
theorem emits4_no_options (s : Machine) (req : Send) (bytes : List UInt8)
    (emits : Emits4 s req bytes) (options : req.options = []) :
    Ipv4Encodes (Reassembly4.datagramOf bytes []) bytes := by
  simp only [Emits4, options, List.length_nil] at emits
  simp only [Nat.zero_add, Nat.reduceDiv, Nat.mul_zero, Nat.add_zero,
    Nat.sub_self] at emits
  obtain ⟨len, first, tos, total, reserved, df, mf, offset, ttl, protocol,
    source, destination, area, checksum, canonical, body⟩ := emits
  have ihl : v4Ihl bytes = 5 := by simp [v4Ihl, first]
  have header : v4HeaderLen bytes = 20 := by simp [v4HeaderLen, ihl]
  have meaning : ipv4Meaning bytes true = some (Reassembly4.datagramOf bytes []) := by
    simp [ipv4Meaning, Reassembly4.datagramOf, header, ihl, total, len,
      slice, frameIpv4Options, interpretAll]
  have valid : Ipv4Valid bytes true := by
    intro e
    cases e <;>
      simp [Ipv4HasError, v4Version, first, ihl, header, total, len, reserved,
        v4ReservedFlag, mf, Ipv4OptionsError, slice, frameIpv4Options,
        V4HeaderTrusted, checksum]
  exact ⟨valid, total.symm, by simpa [header] using canonical, by simp [Reassembly4.datagramOf],
    meaning⟩

theorem echo4_body_length (body data : List UInt8) (id sq : BitVec 16)
    (long : 8 ≤ body.length) (message : icmp4Message body = .echoReply 0 id sq data) :
    body.length = 8 + data.length := by
  have content : body.drop 8 = data := by
    unfold icmp4Message at message
    split at message <;> simp at message
    exact message.2.2.2
  have sizes := congrArg List.length content
  simp only [List.length_drop] at sizes
  omega

/-- The complete encoded IPv4 Echo contract for requests without IP
options. The full reflected-options case is proved separately below. -/
theorem echo4_encoded_no_options (cfg : Config) (codec : FictionetSpec.Ip.Interface.Codec)
    (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (queued sending : Machine) (c : Control) (request : Ipv4Datagram)
    (specific : List UInt8) (received : Received4 cfg c request specific)
    (code : BitVec 8) (id sq : BitVec 16) (data body bytes : List UInt8)
    (message : icmp4Message c.bytes = .echo code id sq data)
    (replyable : singleHost4 cfg c.source = true) (ttlPositive : 0 < queued.ttl)
    (controlOptions : options4 c.header = []) (requestOptions : request.header.options = [])
    (encoded : encodeIcmp codec (echoReply4 cfg queued c specific id sq data) = some body)
    (emits : Emits4 sending ((echoReply4 cfg queued c specific id sq data).request body) bytes) :
    EchoReplyFor (addr4 specific)
      (some 65535) request
      (Reassembly4.datagramOf bytes []) := by
  let n := 65535
  let kept := data.take (n - 28)
  have reply : echoReply4 cfg queued c specific id sq data =
      ⟨specific, c.source, 0, queued.ttl, [], .v4 (.echoReply 0 id sq kept), true⟩ := by
    simp [echoReply4, echoOptions4, returnRoute4, controlOptions, n, kept]
  have payloadContract := encodeIcmp4_contract codec contract _ (.echoReply 0 id sq kept)
    body (by rw [reply]) encoded
  have long := (encodeIcmp_sound codec contract _ body encoded).1
  have bodyLength := echo4_body_length body kept id sq long
    (icmp4Message_of_meaning payloadContract.2.1)
  have noOptions : ((echoReply4 cfg queued c specific id sq data).request body).options = [] := by
    rw [reply]; rfl
  have ipContract := emits4_no_options sending _ bytes emits noOptions
  have wire := emits
  simp only [Emits4, reply, IcmpOutgoing.request, IcmpOutgoing.ipv6, Send.options, Send.payload,
    Send.tos, Send.dontFragment, Send.hopLimit, Send.protocol, Send.source, Send.destination,
    Bool.false_eq_true,
    ite_false, List.length_nil, Nat.zero_add, Nat.reduceDiv, Nat.mul_zero, Nat.add_zero,
    Nat.sub_self, Option.getD_some] at wire
  obtain ⟨len, first, tos, total, reserved, df, mf, offset, ttl, protocol,
    source, destination, area, checksum, canonical, payload⟩ := wire
  have ihl : v4Ihl bytes = 5 := by simp [v4Ihl, first]
  have header : v4HeaderLen bytes = 20 := by simp [v4HeaderLen, ihl]
  have outPayload : (Reassembly4.datagramOf bytes []).payload = body := by
    simp [Reassembly4.datagramOf, header, total, len, slice, payload]
  have outSource : (Reassembly4.datagramOf bytes []).header.src = addr4 specific := by
    change BitVec.ofNat 32 (v4Src bytes) = _
    rw [addr4_source, source]
  have outDestination : (Reassembly4.datagramOf bytes []).header.dst = addr4 c.source := by
    change BitVec.ofNat 32 (v4Dst bytes) = _
    rw [addr4_destination, destination]
  have outTtl : (Reassembly4.datagramOf bytes []).header.ttl.toNat = queued.ttl := by
    change v4Ttl bytes % 256 = _
    have bound : v4Ttl bytes < 256 := byteAt_lt bytes 8
    rw [Nat.mod_eq_of_lt bound, ttl]
  have sourceSpecified : ¬ v4IsThisNetwork request.header.src := by
    rw [received.src]
    apply (thisNetwork4_iff _ received.sourceLength).not.mpr
    simp only [singleHost4, Bool.and_eq_true, bne_iff_ne] at replyable
    exact replyable.1.1.1.1.1
  obtain ⟨_, _, meaning, _⟩ := received4_prefix received
  rw [message] at meaning
  refine ⟨⟨bytes, ipContract⟩, ?_, by omega, sourceSpecified, ?_, code, id, sq, data, kept,
    meaning, outSource, ?_, ?_, ?_, ?_⟩
  · simp [Ipv4Whole, Reassembly4.datagramOf, offset, mf]
  · rw [outDestination]
    simpa only [received.src] using sourceSpecified
  · simp [Reassembly4.datagramOf, protocol]
  · rw [outPayload]; exact payloadContract
  · change if (Reassembly4.datagramOf bytes []).header.ihl.toNat * 4 + 8 + data.length ≤ n
      then kept = data else kept <+: data ∧
        (Reassembly4.datagramOf bytes []).header.totalLength.toNat = n
    have outIhl : (Reassembly4.datagramOf bytes []).header.ihl.toNat = 5 := by
      simp [Reassembly4.datagramOf, ihl]
    rw [outIhl]
    split
    · exact List.take_of_length_le (by omega)
    · refine ⟨List.take_prefix _ _, ?_⟩
      have size : v4TotalLength bytes < 65536 := by
        simp only [v4TotalLength, be16_eq, Nat.reduceAdd]
        have := byteAt_lt bytes 2
        have := byteAt_lt bytes 3
        omega
      change v4TotalLength bytes % 65536 = n
      rw [Nat.mod_eq_of_lt size, total, len]
      have keptLength : kept.length = min (n - 28) data.length := List.length_take
      have room : 28 ≤ n := by decide
      omega
  · simp [ReturnRouteRule, requestOptions, outDestination, received.src]

/-- The packet interpretation written directly from its wire fields. -/
def sentPacket6 (bytes : List UInt8) (exts : List Ipv6ExtEntry)
    (offset : Nat) (body : List UInt8) : Ipv6Packet :=
  { header :=
      { trafficClass := BitVec.ofNat 8 (v6TrafficClass bytes)
        flowLabel := BitVec.ofNat 20 (v6FlowLabel bytes)
        payloadLength := BitVec.ofNat 16 (v6PayloadLength bytes)
        nextHeader := BitVec.ofNat 8 (v6NextHeader bytes)
        hopLimit := BitVec.ofNat 8 (v6HopLimit bytes)
        src := BitVec.ofNat 128 (v6Src bytes)
        dst := BitVec.ofNat 128 (v6Dst bytes) }
    exts := exts
    tail := .upper 58 offset
    body := body }

/-- An ordinary ICMPv6 emission has the protocol's full IP encoder contract.
No protocol validity premise is supplied: it follows from the engine's fields. -/
theorem emits6_ordinary (cfg : Ipv6Config) (s : Machine) (req : Send) (bytes : List UInt8)
    (emits : Emits6 s req bytes) (protocol : req.protocol = 58)
    (ordinary : req.payload.length ≤ 65535) :
    Ipv6Encodes cfg (sentPacket6 bytes [] 40 req.payload) bytes := by
  have notLarge : ¬ req.payload.length > 65535 := by omega
  simp only [Emits6, sendPayloadLength6, notLarge, false_and, ite_false] at emits
  obtain ⟨len, version, traffic, payload, base, hop, source, destination, next, body⟩ := emits
  rw [protocol] at next
  have plen : v6PacketPayloadLength bytes = req.payload.length := by
    unfold v6PacketPayloadLength
    by_cases zero : v6PayloadLength bytes = 0
    · have empty : req.payload.length = 0 := by omega
      simp [zero, v6JumboField, v6NextHeader, next, empty]
    · rw [ite_eq_right zero, base]
  have sliced : slice bytes 40 (v6PacketPayloadLength bytes) = req.payload := by
    rw [plen]
    simp only [slice, body]
    exact List.take_of_length_le (Nat.le_refl _)
  have walked : ipv6Walk cfg bytes =
      { exts := [], soft := [], result := .ok (.upper 58 40) } := by
    simp [ipv6Walk, v6NextHeader, next, nhHopByHop, v6Payload, sliced, walkChain,
      nhNoNext, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6]
  have valid : Ipv6Valid cfg bytes := by
    intro e
    cases e <;> simp [Ipv6HasError, v6Version, version, walked, plen, len]
  have meaning : ipv6Meaning cfg bytes = some (sentPacket6 bytes [] 40 req.payload) := by
    simp [ipv6Meaning, walked, len, plen, v6Version, version, sentPacket6,
      Ipv6Tail.offset, slice, body]
  refine ⟨valid, by omega, meaning, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [v6JumboField, v6NextHeader, next]
  · intro off eq
    cases eq
  · simp [sentPacket6]
  · intro off eq
    cases eq
  · intro off eq
    cases eq
  · simp [sentPacket6]

theorem drop_byte (bytes : List UInt8) (off : Nat) (inside : off < bytes.length) :
    bytes.drop off = UInt8.ofNat (byteAt bytes off) :: bytes.drop (off + 1) := by
  rw [List.drop_eq_getElem_cons inside]
  simp [byteAt, List.getElem?_eq_getElem inside]

theorem drop_split (bytes : List UInt8) (off count : Nat) :
    bytes.drop off = slice bytes off count ++ bytes.drop (off + count) := by
  simp [slice]

theorem be32_slice_four (bytes : List UInt8) (off : Nat) :
    be32 (slice bytes off 4) 0 = be32 bytes off := by
  simp [slice, be32_eq, byteAt_take, byteAt_drop]

/-- The Jumbo extension inserted by the engine is the complete, valid
Hop-by-Hop extension recognized by the protocol walker. -/
theorem emits6_jumbo (cfg : Ipv6Config) (s : Machine) (req : Send) (bytes : List UInt8)
    (emits : Emits6 s req bytes) (protocol : req.protocol = 58)
    (large : 65535 < req.payload.length) :
    Ipv6Encodes cfg
      (sentPacket6 bytes [⟨40, .hopByHop [.jumboPayload
        (BitVec.ofNat 32 (req.payload.length + 8))], 58⟩] 48 req.payload) bytes := by
  simp [Emits6, sendPayloadLength6, large, protocol] at emits
  obtain ⟨len, version, traffic, payload, base, hop, source, destination,
    next, next40, len41, type42, len43, jumbo44, body⟩ := emits
  let area := slice bytes 44 4
  have areaLen : area.length = 4 := by simp [area, slice]; omega
  have areaValue : be32 area 0 = req.payload.length + 8 := by
    change be32 (slice bytes 44 4) 0 = req.payload.length + 8
    rw [be32_slice_four, jumbo44]
  have wire : bytes.drop 40 = [58, 0, 194, 4] ++ area ++ req.payload := by
    rw [drop_byte bytes 40 (by omega), drop_byte bytes 41 (by omega),
      drop_byte bytes 42 (by omega), drop_byte bytes 43 (by omega),
      drop_split bytes 44 4, body]
    simp [next40, len41, type42, len43, area]
  have options : slice bytes 42 6 = [194, 4] ++ area := by
    have dropped := congrArg (List.drop 2) wire
    simp only [List.drop_drop] at dropped
    simpa [slice, areaLen] using congrArg (List.take 6) dropped
  have jumbo : v6JumboField bytes = some (42, req.payload.length + 8) := by
    simp only [v6JumboField, v6NextHeader, next, len41, Nat.mul_zero, Nat.add_zero]
    rw [ite_eq_left (show True ∧ bytes.length ≥ 48 from ⟨trivial, by omega⟩), options]
    simp [findJumboPayload, areaLen, areaValue]
  have plen : v6PacketPayloadLength bytes = req.payload.length + 8 := by
    simp [v6PacketPayloadLength, base, jumbo]
  have full : v6Payload bytes = [58, 0, 194, 4] ++ area ++ req.payload := by
    simp only [v6Payload, slice, plen, wire]
    exact List.take_of_length_le (by simp [areaLen]; omega)
  have optionWalk : walkOptions cfg true 40 0 42 ([194, 4] ++ area) =
      { options := [.jumboPayload (BitVec.ofNat 32 (req.payload.length + 8))],
        soft := [], stop := none } := by
    simp [walkOptions, areaLen, areaValue, List.take_of_length_le,
      show ¬ req.payload.length + 8 ≤ 65535 by omega]
  simp only [List.cons_append, List.nil_append] at optionWalk
  have tailWalk : walkChain cfg (req.payload.length + 8) 58 40 false 48 req.payload 0 =
      { exts := [], soft := [], result := .ok (.upper 58 48) } := by
    rw [walkChain]
    simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6]
  have walked : ipv6Walk cfg bytes =
      { exts := [⟨40, .hopByHop [.jumboPayload
          (BitVec.ofNat 32 (req.payload.length + 8))], 58⟩],
        soft := [], result := .ok (.upper 58 48) } := by
    have validJumbo : v6ValidJumboField bytes = some (42, req.payload.length + 8) := by
      simp [v6ValidJumboField, jumbo, Option.filter, show 65535 < req.payload.length + 8 by omega]
    unfold ipv6Walk
    rw [base, show v6NextHeader bytes = 0 from next, validJumbo, plen, full]
    simp only [nhHopByHop, Option.some_ne_none, and_false, ite_false]
    rw [walkChain]
    simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, byteAt, areaLen, slice, tailWalk]
    rw [optionWalk]
  have valid : Ipv6Valid cfg bytes := by
    intro e
    cases e <;> simp [Ipv6HasError, v6Version, version, walked, plen, len]
  have meaning : ipv6Meaning cfg bytes = some
      (sentPacket6 bytes [⟨40, .hopByHop [.jumboPayload
        (BitVec.ofNat 32 (req.payload.length + 8))], 58⟩] 48 req.payload) := by
    simp [ipv6Meaning, walked, len, plen, v6Version, version, sentPacket6,
      Ipv6Tail.offset, slice, body]
    omega
  refine ⟨valid, by omega, meaning, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [show v6NextHeader bytes = 0 from next, full, chainHasFragment]
    simp [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth, extSize, byteAt, areaLen]
    rw [chainHasFragment]
    simp [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth]
  · intro off eq
    cases eq
  · simp [sentPacket6]
  · intro off eq
    cases eq
  · intro off eq
    cases eq
  · simp [sentPacket6]

/-- Both choices made by the engine's sender have the protocol encoder
contract, including its automatically inserted Jumbo Payload option. -/
theorem emits6_encodes (cfg : Ipv6Config) (s : Machine) (req : Send) (bytes : List UInt8)
    (emits : Emits6 s req bytes) (protocol : req.protocol = 58) :
    ∃ exts off, Ipv6Encodes cfg (sentPacket6 bytes exts off req.payload) bytes := by
  by_cases large : 65535 < req.payload.length
  · exact ⟨_, _, emits6_jumbo cfg s req bytes emits protocol large⟩
  · exact ⟨_, _, emits6_ordinary cfg s req bytes emits protocol (by omega)⟩

theorem addr6_nonzero (a : List UInt8) (length : a.length = 16)
    (specified : unspecified6 a = false) : (addr6 a).toNat ≠ 0 := by
  intro zero
  have bytes : a = List.replicate 16 0 := by
    rw [← natBytes_addr6 a length, zero]
    decide
  rw [bytes] at specified
  exact absurd specified (by decide)

theorem addr6_not_loopback (a : List UInt8) (length : a.length = 16)
    (notLoop : loopback6 a = false) : (addr6 a).toNat ≠ 1 := by
  intro one
  have bytes : a = List.replicate 15 0 ++ [1] := by
    rw [← natBytes_addr6 a length, one]
    decide
  rw [bytes] at notLoop
  exact absurd notLoop (by decide)

theorem addr6_not_multicast (a : List UInt8) (length : a.length = 16)
    (notGroup : multicast6 a = false) : v6IsMulticast (addr6 a).toNat = false := by
  obtain ⟨head, _⟩ := addr6_head a length
  simp only [multicast6, beq_eq_false_iff_ne] at notGroup
  simp only [v6IsMulticast, decide_eq_false_iff_not]
  omega

/-- The source selected for a received Echo Request is an owned unicast
address, including the ordinary unicast-destination branch. -/
theorem echo6_source_valid (cfg : Config) (valid : cfg.Valid) (c : Control)
    (source : List UInt8) (destinationLength : c.destination.length = 16)
    (destined : (cfg.own6 c.destination ||
      (multicast6 c.destination && cfg.groups6 c.destination)) = true)
    (notLoop : loopback6 c.destination = false) (chosen : EchoSource6 cfg c source) :
    source.length = 16 ∧ cfg.own6 source = true ∧ multicast6 source = false ∧
      unspecified6 source = false ∧ loopback6 source = false := by
  unfold EchoSource6 at chosen
  split at chosen
  · exact ⟨chosen.1, chosen.2.1, chosen.2.2.1, chosen.2.2.2.2.1,
      chosen.2.2.2.2.2⟩
  · rename_i ordinary
    have notGroup : multicast6 c.destination = false := by
      cases h : multicast6 c.destination <;> simp_all
    have mine : cfg.own6 c.destination = true := by
      simpa [notGroup] using destined
    subst source
    exact ⟨destinationLength, mine, notGroup, (valid.own6 _ mine).2.2, notLoop⟩

/-- The emitted octets, rather than only the queued message, satisfy the
Echo Reply contract for every IPv6 body. The body contract comes
from the same codec call used by the pending-message operation. -/
theorem echo6_encoded (cfg : Config) (valid : cfg.Valid) (cfg6 : Ipv6Config)
    (codec : FictionetSpec.Ip.Interface.Codec)
    (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (queued sending : Machine) (c : Control) (source : List UInt8)
    (code : BitVec 8) (id sq : BitVec 16) (data body bytes : List UInt8)
    (destinationLength : c.destination.length = 16)
    (sourceLength : c.source.length = 16)
    (destined : (cfg.own6 c.destination ||
      (multicast6 c.destination && cfg.groups6 c.destination)) = true)
    (notLoopDest : loopback6 c.destination = false)
    (notGroupSource : multicast6 c.source = false)
    (replyable : unspecified6 c.source = false ∧ loopback6 c.source = false)
    (chosen : EchoSource6 cfg c source)
    (request : icmp6Meaning c.bytes = some (.echoRequest code id sq data))
    (encoded : encodeIcmp codec (echoReply6 queued c source id sq data) = some body)
    (emits : Emits6 sending ((echoReply6 queued c source id sq data).request body) bytes) :
    Icmp6EchoReplyFor cfg6 (nodeAddresses cfg) (addr6 c.source)
      (addr6 c.destination) c.bytes bytes := by
  have addresses := echo6_source_valid cfg valid c source destinationLength destined notLoopDest chosen
  have bodyEncoded := (encodeIcmp6_contract codec contract _ _ body rfl encoded).2.2
  obtain ⟨exts, off, ipEncoded⟩ := emits6_encodes cfg6 sending _ bytes emits rfl
  have src : source6 bytes = source := emits.2.2.2.2.2.2.1
  have dst : destination6 bytes = c.source := emits.2.2.2.2.2.2.2.1
  have srcAddr : BitVec.ofNat 128 (v6Src bytes) = addr6 source := by
    rw [v6Src_addr6, src]
    simp
  have dstAddr : BitVec.ofNat 128 (v6Dst bytes) = addr6 c.source := by
    rw [v6Dst_addr6, dst]
    simp
  have fields := echo6_reply (s := queued) id sq data destinationLength chosen
  have own : (nodeAddresses cfg).ownUnicast (addr6 source) := by
    show cfg.own6 (natBytes 16 (addr6 source).toNat) = true
    rw [natBytes_addr6 _ addresses.1]
    exact addresses.2.1
  refine ⟨addr6_nonzero _ sourceLength replyable.1, code, id, sq, data, request, ?_,
    dstAddr, ?_, ?_⟩
  · refine ⟨sentPacket6 bytes exts off body, off, ipEncoded, ?_, rfl, ?_⟩
    · change Ipv6NodeMaySend _ _
        { trafficClass := _, flowLabel := _, payloadLength := _, nextHeader := _,
          hopLimit := _, src := _, dst := _ }
      simp only [Ipv6NodeMaySend, srcAddr, dstAddr]
      refine ⟨Or.inl own, addr6_not_multicast _ addresses.1 addresses.2.2.1,
        addr6_nonzero _ sourceLength replyable.1, ?_, ?_⟩
      · intro bad
        rw [addr6_not_multicast _ sourceLength notGroupSource] at bad
        cases bad.1
      · intro _
        exact ⟨addr6_not_loopback _ addresses.1 addresses.2.2.2.2,
          addr6_not_loopback _ sourceLength replyable.2⟩
    · simpa only [sentPacket6, srcAddr, echoReply6] using bodyEncoded
  · rw [srcAddr]
    exact fields.2.2.2.1
  · rw [srcAddr]
    exact fields.2.2.2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Every reply actually produced while handling a received IPv6 control,
then encoded through the engine's operation and emitted as a datagram, is
the protocol's Echo Reply. Header acceptance supplies all address facts. -/
theorem received6_echo_encoded (cfg : Config) (valid : cfg.Valid) (cfg6 : Ipv6Config)
    (codec : FictionetSpec.Ip.Interface.Codec)
    (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (queued sending : Machine) (p : List UInt8) (limit position : Nat)
    (fragmented : Bool) (specific : Option (List UInt8)) (effect : IcmpEffect)
    (o : IcmpOutgoing) (body bytes : List UInt8)
    (wellFormed : WellFormed6 p) (addressed : Addressed6 cfg p)
    (accepted : ValidIcmp (control6 p limit position fragmented specific))
    (action : IcmpAction cfg queued (control6 p limit position fragmented specific) effect)
    (outgoing : o ∈ effect.outgoing) (encoded : encodeIcmp codec o = some body)
    (emits : Emits6 sending (o.request body) bytes) :
    Icmp6EchoReplyFor cfg6 (nodeAddresses cfg) (addr6 (source6 p))
      (addr6 (destination6 p)) (slice p position (limit - position)) bytes := by
  have packetLength := wellFormed.1
  have sourceLength : (source6 p).length = 16 := by
    simp only [source6, slice, List.length_take, List.length_drop]
    omega
  have destinationLength : (destination6 p).length = 16 := by
    simp only [destination6, slice, List.length_take, List.length_drop]
    omega
  cases action with
  | echo6 code id sq data source family message chosen replyable =>
    have same : o = echoReply6 queued (control6 p limit position fragmented specific)
        source id sq data := by simpa only [List.mem_singleton] using outgoing
    subst o
    have meaning := icmp6Meaning_of_length
      (control6 p limit position fragmented specific).bytes accepted.2.1
    rw [message] at meaning
    exact echo6_encoded cfg valid cfg6 codec contract queued sending
      (control6 p limit position fragmented specific) source code id sq data
      body bytes destinationLength sourceLength addressed.2.1 addressed.1 addressed.2.2.1
      replyable chosen meaning encoded emits
  | error6 =>
    rw [reportReceived_outgoing] at outgoing
    exact absurd outgoing List.not_mem_nil
  | _ =>
    first
      | exact absurd outgoing List.not_mem_nil
      | have impossible := (show (control6 p limit position fragmented specific).ipv6 = false from
          by assumption)
        cases impossible

/-- RFC 1624 section 3: the two zero checksum representations both verify,
but the sender must use the value obtained by computing the checksum. -/
def dualZeroHeader : List UInt8 :=
  [69, 0, 0, 20, 102, 231, 0, 0, 64, 1, 255, 255, 10, 0, 0, 1, 10, 0, 0, 2]

theorem dual_zero_verifies : ChecksumVerifies dualZeroHeader ∧
    dualZeroHeader ≠ withChecksum dualZeroHeader 10 := by
  unfold ChecksumVerifies dualZeroHeader
  decide +kernel

/-- Reaching overflow fifteen is permitted; only incrementing it again
overflows the four-bit field. The received option and the stamped option
must therefore have different receive-processing verdicts. -/
theorem timestamp_last_increment :
    ipv4OptionErrors 20 (.tlv 68 8 [9, 224, 0, 0, 0, 0]) = [] ∧
    reflectOption4 0 [10, 0, 0, 2] [68, 8, 9, 224, 0, 0, 0, 0] =
      [68, 8, 9, 240, 0, 0, 0, 0] ∧
    ipv4OptionErrors 20 (.tlv 68 8 [9, 240, 0, 0, 0, 0]) = [.optionBadFlag 23] ∧
    ipv4OptionErrors 20 (.tlv 68 8 [9, 240, 0, 0, 0, 0]) true = [] := by
  decide +kernel

def timestampRequestHeader : List UInt8 :=
  withChecksum
    [71, 0, 0, 36, 0, 0, 0, 0, 64, 1, 0, 0, 198, 51, 100, 1,
      198, 51, 100, 2, 68, 8, 9, 224, 0, 0, 0, 0] 10

def timestampRequest : List UInt8 :=
  timestampRequestHeader ++ withChecksum [8, 0, 0, 0, 0, 1, 0, 2] 2

/-- A full, addressed Echo Request passes the receive checks. Its Timestamp
option reaches overflow fifteen when the destination records its arrival. -/
theorem timestamp_request_accepted :
    WellFormed4 timestampRequest ∧
    Addressed4 IpSpec.RfcExamples.config timestampRequest .unicast ∧
    Clean4 timestampRequest ∧
    let c := control4 (stampHeader4 0 (some [198, 51, 100, 2])
      (header4 timestampRequest)) (payload4 timestampRequest) false
      (some [198, 51, 100, 2])
    ValidIcmp c ∧
    echoOptions4 (start IpSpec.RfcExamples.config 0) c [198, 51, 100, 2] =
      [68, 8, 9, 240, 0, 0, 0, 0] := by
  unfold WellFormed4 Addressed4 Clean4 ValidIcmp ValidChecksum ChecksumVerifies
  decide +kernel

def duplicateRecordRequest : List UInt8 :=
  withChecksum
    [71, 0, 0, 36, 0, 0, 0, 0, 64, 1, 0, 0, 198, 51, 100, 1,
      198, 51, 100, 2, 7, 3, 4, 7, 3, 4, 0, 0] 10 ++
    withChecksum [8, 0, 0, 0, 0, 1, 0, 2] 2

/-- Receiving duplicate Record Route options is permitted. The reflected
reply retains one complete area, respecting the sender's at-most-once rule. -/
theorem duplicate_record_reflected_once :
    WellFormed4 duplicateRecordRequest ∧
    Addressed4 IpSpec.RfcExamples.config duplicateRecordRequest .unicast ∧
    Clean4 duplicateRecordRequest ∧
    let c := control4 (header4 duplicateRecordRequest) (payload4 duplicateRecordRequest)
      false (some [198, 51, 100, 2])
    ValidIcmp c ∧
    echoOptions4 (start IpSpec.RfcExamples.config 0) c [198, 51, 100, 2] = [7, 3, 4] := by
  unfold WellFormed4 Addressed4 Clean4 ValidIcmp ValidChecksum ChecksumVerifies
  decide +kernel

def zeroGatewayRequest : List UInt8 :=
  withChecksum
    [71, 0, 0, 36, 0, 0, 0, 0, 64, 1, 0, 0, 198, 51, 100, 1,
      198, 51, 100, 2, 131, 7, 8, 0, 0, 0, 0, 0] 10 ++
    withChecksum [8, 0, 0, 0, 0, 1, 0, 2] 2

/-- An untrusted completed source route can record an unusable return hop.
Receiving it and forming the return route do not authorize sending to an
address in this network. -/
theorem zero_return_gateway_received :
    WellFormed4 zeroGatewayRequest ∧
    Addressed4 IpSpec.RfcExamples.config zeroGatewayRequest .unicast ∧
    Clean4 zeroGatewayRequest ∧
    let c := control4 (header4 zeroGatewayRequest) (payload4 zeroGatewayRequest)
      false (some [198, 51, 100, 2])
    ValidIcmp c ∧
    (echoReply4 IpSpec.RfcExamples.config (start IpSpec.RfcExamples.config 0)
      c [198, 51, 100, 2] 1 2 []).destination = [0, 0, 0, 0] := by
  unfold WellFormed4 Addressed4 Clean4 ValidIcmp ValidChecksum ChecksumVerifies
  decide +kernel

/-- The control `Dispatch4.icmp` hands the ICMP layer for `zeroGatewayRequest`
at the start state. -/
def zeroGatewayControl : Control :=
  control4 (stampHeader4 0 (some [198, 51, 100, 2]) (header4 zeroGatewayRequest))
    (payload4 zeroGatewayRequest) false (some [198, 51, 100, 2])

/-- The start state with that control waiting. -/
def zeroGatewayMiddle : Machine :=
  { start IpSpec.RfcExamples.config 0 with controls := [zeroGatewayControl] }

/-- The Echo Reply the responder queues for it. -/
def zeroGatewayReply : IcmpOutgoing :=
  echoReply4 IpSpec.RfcExamples.config zeroGatewayMiddle zeroGatewayControl
    [198, 51, 100, 2] 1 2 []

/-- The state after the request is received: the reply waits alone. -/
def zeroGatewayQueued : Machine :=
  ({ outgoing := [zeroGatewayReply] } : IcmpEffect).apply { zeroGatewayMiddle with controls := [] }

/-- A reachable state whose ICMP queue head is an IPv4 message to 0.0.0.0:
from the start state, `zeroGatewayRequest` is received (`Transition.packet4`:
a whole datagram, dispatched to ICMP, answered by the Echo responder), and
its Echo Reply, addressed along the recorded return route, waits at the head
of the queue. So `invalid_icmp4_route_refused` applies to a state the engine
reaches. -/
theorem zero_gateway_queued :
    ∃ s, Run IpSpec.RfcExamples.config (start IpSpec.RfcExamples.config 0) s ∧
      ∃ o rest, s.icmpTransmitted = o :: rest ∧ o.ipv6 = false ∧ o.destination = [0, 0, 0, 0] := by
  have t : Transition IpSpec.RfcExamples.config (start IpSpec.RfcExamples.config 0)
      (.packet4 zeroGatewayRequest .unicast) zeroGatewayQueued := by
    apply Transition.packet4 _ zeroGatewayMiddle zeroGatewayQueued zeroGatewayRequest .unicast
    · apply Receive4.whole _ (start IpSpec.RfcExamples.config 0) zeroGatewayMiddle
      · unfold WellFormed4 ChecksumVerifies; decide +kernel
      · unfold Addressed4; decide +kernel
      · unfold Clean4; decide +kernel
      · decide +kernel
      · exact Or.inl rfl
      · exact Dispatch4.icmp _ (some [198, 51, 100, 2]) (by decide +kernel)
          (by
            unfold SpecDest
            simp only [Bool.false_eq_true, ↓reduceIte]
            split
            · rename_i group
              exact absurd group (by decide +kernel)
            · decide +kernel)
          (by unfold ValidIcmp ValidChecksum ChecksumVerifies; decide +kernel)
    · apply IcmpDrain.control zeroGatewayMiddle zeroGatewayQueued zeroGatewayControl [] _ rfl
      · exact IcmpAction.echo4 0 1 2 [] [198, 51, 100, 2] rfl (by decide +kernel) rfl
          (by decide +kernel)
      · apply IcmpDrain.done <;> rfl
  exact ⟨zeroGatewayQueued, .step _ .refl t, zeroGatewayReply, [], rfl, rfl, by decide +kernel⟩

/-- `invalid_icmp4_route_refused` for every state, given an encoding of the
head: the refusal is a transition. -/
theorem invalid_icmp4_route_encoded (cfg : Config) (s : Machine) (o : IcmpOutgoing)
    (rest : List IcmpOutgoing) (payload : List UInt8)
    (head : s.icmpTransmitted = o :: rest) (family : o.ipv6 = false)
    (encoded : IcmpEncoded o payload)
    (invalid : thisNetwork4 o.destination = true ∨ loopback4 o.destination = true) :
    Transition cfg s .emitIcmp
      ({ s with icmpTransmitted := rest }.emit (.refused (o.request payload))) := by
  apply Transition.emitIcmpNoRoute s o rest payload head encoded
  rintro ⟨hop, routes, route⟩
  obtain ⟨specified, notLoopback⟩ := route.2.2 family
  rcases invalid with invalid | invalid
  · rw [invalid] at specified
    cases specified
  · rw [invalid] at notLoopback
    cases notLoopback

/-- A reflected unusable IPv4 hop fails through the ordinary observable
send refusal, releasing the pending response instead of sending an illegal
destination or leaving the queue stuck. In every state the engine reaches,
the refusal is enabled and its payload is the message's one encoding
(`no_route_refused`, `IpIcmpEncodable.lean`). -/
theorem invalid_icmp4_route_refused (cfg : Config) (now : Nat) (s : Machine)
    (run : Run cfg (start cfg now) s) (o : IcmpOutgoing) (rest : List IcmpOutgoing)
    (head : s.icmpTransmitted = o :: rest) (family : o.ipv6 = false)
    (invalid : thisNetwork4 o.destination = true ∨ loopback4 o.destination = true) :
    ∃ payload, IcmpEncoded o payload ∧
      Transition cfg s .emitIcmp
        ({ s with icmpTransmitted := rest }.emit (.refused (o.request payload))) ∧
      ∀ other, IcmpEncoded o other → other = payload := by
  apply no_route_refused run o rest head
  rintro ⟨hop, routes, route⟩
  obtain ⟨specified, notLoopback⟩ := route.2.2 family
  rcases invalid with invalid | invalid
  · rw [invalid] at specified
    cases specified
  · rw [invalid] at notLoopback
    cases notLoopback

#print axioms dual_zero_verifies
#print axioms timestamp_request_accepted
#print axioms duplicate_record_reflected_once
#print axioms zero_return_gateway_received
#print axioms invalid_icmp4_route_refused
#print axioms invalid_icmp4_route_encoded
#print axioms zero_gateway_queued
#print axioms encodeIcmp4_contract
#print axioms encodeIcmp6_contract
#print axioms return_route_bytes_sound
#print axioms emits4_no_options
#print axioms echo4_encoded_no_options
#print axioms emits6_ordinary
#print axioms emits6_jumbo
#print axioms echo6_encoded
#print axioms received6_echo_encoded

end IpSpec.Interface
