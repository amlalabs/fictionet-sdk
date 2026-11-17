import IpEchoOrigin4
import IpEchoReturnRoute4
import IpEchoEnvelope4
import IpTtlBound
import IpPathMtuBounds

namespace IpSpec.Interface

open FictionetSpec.Ip

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Common encoded Echo proof for whole and reassembled receptions. The two
reception wrappers establish the header and semantic request provenance. -/
theorem echo4_context_encoded (cfg : Config) (valid : cfg.Valid)
    (codec : FictionetSpec.Ip.Interface.Codec) (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (queued sending : Machine) (ttl : Ttl.Valid queued) (paths : PathMtuRowsValid cfg queued)
    (c : Control) (request : Ipv4Datagram) (specific header : Bytes) (receivedAt : Nat)
    (received : Received4 cfg c request specific) (long : 20 ≤ header.length)
    (exactHeader : header.length = v4Ihl header * 4)
    (optionsClear : optionFault header.length (header.drop 20) 20 = none)
    (context : c.header = stampHeader4 receivedAt (some specific) header)
    (framed : (frameIpv4Options 20 ((header4 c.header).drop 20)).error = none)
    (receivedRoutes : request.header.options.filter Ipv4Option.isSourceRoute =
      framedSourceRoutes 20 ((header4 c.header).drop 20))
    (closed : ¬ Ipv4IncompleteSourceRoute request)
    (code : BitVec 8) (id sq : BitVec 16) (data body bytes : Bytes)
    (message : icmp4Message c.bytes = .echo code id sq data)
    (replyable : singleHost4 cfg c.source = true)
    (encoded : encodeIcmp codec (echoReply4 cfg queued c specific id sq data) = some body)
    (emits : Emits4 sending ((echoReply4 cfg queued c specific id sq data).request body) bytes)
    (hop : Bytes) (routes : List Route)
    (route : IcmpRoute cfg sending (echoReply4 cfg queued c specific id sq data) hop routes) :
    EchoReplyFor (addr4 specific)
      (some (min 65535 (emtuS4 cfg queued specific (returnRoute4 c).1 0))) request
      (emittedMeaning4 sending ((echoReply4 cfg queued c specific id sq data).request body) bytes) := by
  have specificLength := specific4_length cfg valid c.destination specific received.destinationLength received.specific
  have short := echoOptions4_received_budget queued c specific header receivedAt specificLength
    long exactHeader optionsClear context
  obtain ⟨optionsValid, security, outputRoutes⟩ := echo_wire_context queued c specific header
    receivedAt sending.now specificLength received.sourceLength long exactHeader optionsClear context
  have minimum := emtuS4_minimum valid paths specific (returnRoute4 c).1 0
  have room : 20 + 4 * (((echoOptions4 queued c specific).length + 3) / 4) + 8 ≤
      min 65535 (emtuS4 cfg queued specific (returnRoute4 c).1 0) := by omega
  have destination : (emittedMeaning4 sending ((echoReply4 cfg queued c specific id sq data).request body)
      bytes).header.dst = addr4 (returnRoute4 c).1 := by
    have wire := emits
    simp only [Emits4] at wire
    change BitVec.ofNat 32 (v4Dst bytes) = _
    rw [addr4_destination, wire.2.2.2.2.2.2.2.2.2.2.2.1]
    rfl
  have sourceShort : (returnRoute4 c).2.flatten.length ≤ 40 := by
    rw [echoOptions4_chunks] at short
    simp only [List.flatten_append, List.length_append] at short
    omega
  have returned := echo_return_route c request _ received.sourceLength received.src framed receivedRoutes
    closed sourceShort destination outputRoutes
  apply echo4_encoded_envelope cfg codec contract queued sending c request specific received code id sq data body
    bytes message replyable ttl.1 short room encoded emits optionsValid _ returned hop routes route
  intro option member
  have absent := security option member
  cases option with
  | security => exact False.elim absent
  | other kind data => split <;> simp_all [EchoNoSecurity4]
  | _ => trivial

#print axioms echo4_context_encoded

end IpSpec.Interface
