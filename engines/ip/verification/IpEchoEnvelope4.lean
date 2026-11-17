import IpEchoEncoded
import IpEmit4Encoded

namespace IpSpec.Interface

open FictionetSpec.Ip

/-- Join the actual ICMP encoder and IP emission to the complete Echo
contract. The reception wrapper derives the option and return-route facts. -/
theorem echo4_encoded_envelope (cfg : Config) (codec : FictionetSpec.Ip.Interface.Codec)
    (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (queued sending : Machine) (c : Control) (request : Ipv4Datagram)
    (specific : List UInt8) (received : Received4 cfg c request specific)
    (code : BitVec 8) (id sq : BitVec 16) (data body bytes : List UInt8)
    (message : icmp4Message c.bytes = .echo code id sq data)
    (replyable : singleHost4 cfg c.source = true) (ttlPositive : 0 < queued.ttl)
    (short : (echoOptions4 queued c specific).length ≤ 40)
    (room : 20 + 4 * (((echoOptions4 queued c specific).length + 3) / 4) + 8 ≤
      min 65535 (emtuS4 cfg queued specific (returnRoute4 c).1 0))
    (encoded : encodeIcmp codec (echoReply4 cfg queued c specific id sq data) = some body)
    (emits : Emits4 sending ((echoReply4 cfg queued c specific id sq data).request body) bytes)
    (optionsValid : ∀ e, ¬ Ipv4OptionsError
      (emittedOptions4 sending ((echoReply4 cfg queued c specific id sq data).request body)) e true)
    (security : ∀ o ∈ (frameIpv4Options 20
        (emittedOptions4 sending ((echoReply4 cfg queued c specific id sq data).request body))).items.map
          (fun item => decodeIpv4Option item.2),
      match o with
      | .security level _ _ _ => Ipv4SecurityLevel level
      | .other 130 _ => False
      | _ => True)
    (returned : ReturnRouteRule request
      (emittedMeaning4 sending ((echoReply4 cfg queued c specific id sq data).request body) bytes))
    (hop : Bytes) (routes : List Route)
    (route : IcmpRoute cfg sending (echoReply4 cfg queued c specific id sq data) hop routes) :
    EchoReplyFor (addr4 specific)
      (some (min 65535 (emtuS4 cfg queued specific (returnRoute4 c).1 0))) request
      (emittedMeaning4 sending ((echoReply4 cfg queued c specific id sq data).request body) bytes) := by
  let opts := echoOptions4 queued c specific
  let words := (opts.length + 3) / 4
  let hlen := 20 + 4 * words
  let n := min 65535 (emtuS4 cfg queued specific (returnRoute4 c).1 0)
  let kept := data.take (n - (hlen + 8))
  let out := emittedMeaning4 sending ((echoReply4 cfg queued c specific id sq data).request body) bytes
  have reply : echoReply4 cfg queued c specific id sq data =
      ⟨specific, (returnRoute4 c).1, 0, queued.ttl, opts,
        .v4 (.echoReply 0 id sq kept), false⟩ := rfl
  have payloadContract := encodeIcmp4_contract codec contract _ (.echoReply 0 id sq kept)
    body (by rw [reply]) encoded
  have long := (encodeIcmp_sound codec contract _ body encoded).1
  have bodyLength := echo4_body_length body kept id sq long
    (icmp4Message_of_meaning payloadContract.2.1)
  have ipContract := emits4_encodes sending _ bytes emits short optionsValid security
  have wire := emits
  simp only [Emits4, reply, IcmpOutgoing.request, IcmpOutgoing.ipv6, Send.options, Send.payload,
    Send.tos, Send.dontFragment, Send.hopLimit, Send.protocol, Send.source, Send.destination,
    Bool.false_eq_true,
    ite_false, Option.getD_some] at wire
  change bytes.length = hlen + body.length ∧ _ at wire
  obtain ⟨len, first, tos, total, reserved, df, mf, offset, ttl, protocol,
    source, destination, area, checksum, canonical, payload⟩ := wire
  have wordsBound : words ≤ 10 := by dsimp [words, opts]; omega
  have ihl : v4Ihl bytes = 5 + words := by
    change byteAt bytes 0 % 16 = _
    change byteAt bytes 0 = 64 + 5 + words at first
    rw [first]
    omega
  have header : v4HeaderLen bytes = hlen := by simp only [v4HeaderLen, ihl, hlen]; omega
  have bodyAt : bytes.drop hlen = body := payload
  have outPayload : out.payload = body := by
    simp [out, emittedMeaning4, Reassembly4.datagramOf, header, total, len, slice, bodyAt]
  have outSource : out.header.src = addr4 specific := by
    change BitVec.ofNat 32 (v4Src bytes) = _
    rw [addr4_source, source]
  have outDestination : out.header.dst = addr4 (returnRoute4 c).1 := by
    change BitVec.ofNat 32 (v4Dst bytes) = _
    rw [addr4_destination, destination]
  have outTtl : out.header.ttl.toNat = queued.ttl := by
    change v4Ttl bytes % 256 = _
    have bound : v4Ttl bytes < 256 := byteAt_lt bytes 8
    rw [Nat.mod_eq_of_lt bound, ttl]
  have sourceSpecified : ¬ v4IsThisNetwork request.header.src := by
    rw [received.src]
    apply (thisNetwork4_iff _ received.sourceLength).not.mpr
    simp only [singleHost4, Bool.and_eq_true, bne_iff_ne] at replyable
    exact replyable.1.1.1.1.1
  have destinationLength : (returnRoute4 c).1.length = 4 := by
    rw [← destination]
    simp only [destination4, slice, List.length_take, List.length_drop]
    dsimp [hlen] at len
    omega
  have destinationSpecified : ¬ v4IsThisNetwork out.header.dst := by
    rw [outDestination]
    apply (thisNetwork4_iff _ destinationLength).not.mpr
    have specified := (route.2.2 rfl).1
    simp only [echoReply4, thisNetwork4] at specified
    intro zero
    rw [zero] at specified
    cases specified
  obtain ⟨_, _, meaning, _⟩ := received4_prefix received
  rw [message] at meaning
  refine ⟨⟨bytes, ipContract⟩, ?_, by rw [outTtl]; exact ttlPositive,
    sourceSpecified, destinationSpecified, code, id, sq, data, kept,
    meaning, outSource, ?_, ?_, ?_, returned⟩
  · simp [Ipv4Whole, emittedMeaning4, Reassembly4.datagramOf, offset, mf]
  · simp [emittedMeaning4, Reassembly4.datagramOf, protocol]
  · rw [outPayload]; exact payloadContract
  · change if out.header.ihl.toNat * 4 + 8 + data.length ≤ n
      then kept = data else kept <+: data ∧ out.header.totalLength.toNat = n
    have outIhl : out.header.ihl.toNat * 4 = hlen := by
      change (v4Ihl bytes % 16) * 4 = hlen
      rw [ihl, Nat.mod_eq_of_lt (by omega)]
      dsimp [hlen]
      omega
    rw [outIhl]
    split
    · apply List.take_of_length_le
      omega
    · refine ⟨List.take_prefix _ _, ?_⟩
      have size : v4TotalLength bytes < 65536 := by
        simp only [v4TotalLength, be16_eq, Nat.reduceAdd]
        have := byteAt_lt bytes 2
        have := byteAt_lt bytes 3
        omega
      change v4TotalLength bytes % 65536 = n
      rw [Nat.mod_eq_of_lt size, total, len, bodyLength]
      have keptLength : kept.length = min (n - (hlen + 8)) data.length := List.length_take
      change hlen + 8 ≤ n at room
      omega

#print axioms echo4_encoded_envelope

end IpSpec.Interface
