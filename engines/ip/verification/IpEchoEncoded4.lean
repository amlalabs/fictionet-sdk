import IpEchoContextEncoded4

namespace IpSpec.Interface

open FictionetSpec.Ip

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Every option and route premise of the encoded Echo contract follows from
the received wire packet and the actual reply construction. -/
theorem received4_echo_encoded (cfg : Config) (valid : cfg.Valid)
    (codec : FictionetSpec.Ip.Interface.Codec) (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (queued sending : Machine) (ttl : Ttl.Valid queued) (paths : PathMtuRowsValid cfg queued)
    (receivedAt : Nat) (p : Bytes) (broadcast : Bool) (specific : Bytes)
    (wellFormed : WellFormed4 p) (addressed : Addressed4 cfg p broadcast) (clean : Clean4 p)
    (chosen : SpecDest cfg false (destination4 (header4 p)) (some specific))
    (accepted : ValidIcmp (control4 (stampHeader4 receivedAt (some specific) (header4 p))
      (payload4 p) false (some specific)))
    (code : BitVec 8) (id sq : BitVec 16) (data body bytes : Bytes)
    (message : icmp4Message (payload4 p) = .echo code id sq data)
    (replyable : singleHost4 cfg (source4 (header4 p)) = true)
    (encoded : encodeIcmp codec (echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific))
      specific id sq data) = some body)
    (emits : Emits4 sending ((echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific))
      specific id sq data).request body) bytes)
    (hop : Bytes) (routes : List Route)
    (route : IcmpRoute cfg sending (echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific))
      specific id sq data) hop routes) :
    let c := control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific)
    ∃ request, ipv4Meaning p = some request ∧
      EchoReplyFor (addr4 specific)
        (some (min 65535 (emtuS4 cfg queued specific (returnRoute4 c).1 0))) request
        (emittedMeaning4 sending ((echoReply4 cfg queued c specific id sq data).request body) bytes) := by
  let c := control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific)
  obtain ⟨request, meaning, received, framed, receivedRoutes, closed⟩ :=
    received4_whole_routes cfg valid receivedAt p broadcast specific wellFormed addressed clean chosen accepted
  have headerLength : (header4 p).length = v4Ihl p * 4 := by
    simp only [header4, List.length_take]
    have := wellFormed.2.2.2.2.1
    have := wellFormed.2.2.2.1
    omega
  have headerLong : 20 ≤ (header4 p).length := by have := wellFormed.2.2.1; omega
  have headerIhl : v4Ihl (header4 p) = v4Ihl p := by
    change byteAt (p.take (v4Ihl p * 4)) 0 % 16 = byteAt p 0 % 16
    rw [Reassembly4.byteAt_take p _ 0 (by omega)]
  have exactHeader : (header4 p).length = v4Ihl (header4 p) * 4 := by rw [headerLength, headerIhl]
  refine ⟨request, meaning, echo4_context_encoded cfg valid codec contract queued sending ttl paths c request
    specific (header4 p) receivedAt received headerLong exactHeader clean.1 rfl framed receivedRoutes closed
      code id sq data body bytes message ?_ encoded emits hop routes route⟩
  change singleHost4 cfg (source4 (stampHeader4 receivedAt (some specific) (header4 p))) = true
  rw [(stamp_addresses receivedAt _ _ headerLong).1]
  exact replyable

#print axioms received4_echo_encoded

/-- The wire contract quantified over each accepted received Echo request and
the concrete ICMP/IP encoding and route selected for its generated response. -/
def Echo4WireContract (cfg : Config) (codec : FictionetSpec.Ip.Interface.Codec)
    (queued sending : Machine) : Prop :=
  ∀ (receivedAt : Nat) (p : Bytes) (broadcast : Bool) (specific : Bytes),
    WellFormed4 p → Addressed4 cfg p broadcast → Clean4 p →
    SpecDest cfg false (destination4 (header4 p)) (some specific) →
    ValidIcmp (control4 (stampHeader4 receivedAt (some specific) (header4 p))
      (payload4 p) false (some specific)) →
    ∀ (code : BitVec 8) (id sq : BitVec 16) (data body bytes : Bytes),
    icmp4Message (payload4 p) = .echo code id sq data →
    singleHost4 cfg (source4 (header4 p)) = true →
    encodeIcmp codec (echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific))
      specific id sq data) = some body →
    Emits4 sending ((echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific))
      specific id sq data).request body) bytes →
    ∀ (hop : Bytes) (routes : List Route),
    IcmpRoute cfg sending (echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific))
      specific id sq data) hop routes →
    let c := control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific)
    ∃ request, ipv4Meaning p = some request ∧
      EchoReplyFor (addr4 specific)
        (some (min 65535 (emtuS4 cfg queued specific (returnRoute4 c).1 0))) request
        (emittedMeaning4 sending ((echoReply4 cfg queued c specific id sq data).request body) bytes)

/-- Reachability supplies the TTL and path-MTU invariants used by the actual
encoded Echo contract; no protocol validity or option interpretation is assumed. -/
theorem Obligations.echo4_wire_contract {State : Type} {engine : Engine State}
    (obligations : Obligations engine) (cfg : Config) (state : State)
    (reachable : engine.Reachable cfg state) (sending : Machine) :
    Echo4WireContract cfg engine.codec (engine.view state) sending := by
  have valid := (obligations.reachable_ready cfg reachable).1
  exact received4_echo_encoded cfg valid engine.codec obligations.codec (engine.view state) sending
    (obligations.ttl_valid cfg state reachable) (obligations.pathMtu_valid cfg reachable)

#print axioms Obligations.echo4_wire_contract

/-- The internal machine queued by actual IPv4 reception inherits the
reachable state's TTL and path-MTU guarantees before ICMP dispatch. -/
theorem Obligations.echo4_wire_contract_after_receive {State : Type} {engine : Engine State}
    (obligations : Obligations engine) (cfg : Config) (state : State)
    (reachable : engine.Reachable cfg state) (queued sending : Machine) (p : Bytes) (broadcast : Bool)
    (receive : Receive4 cfg (engine.view state) p broadcast queued) :
    Echo4WireContract cfg engine.codec queued sending := by
  have valid := (obligations.reachable_ready cfg reachable).1
  have ttl := obligations.ttl_valid cfg state reachable
  have paths := obligations.pathMtu_valid cfg reachable
  have ttlSame := Ttl.receive4_ttl receive
  have queuedTtl : Ttl.Valid queued := by simpa only [Ttl.Valid, ttlSame] using ttl
  have queuedPaths : PathMtuRowsValid cfg queued := by
    simpa only [PathMtuRowsValid, receive4_pathMtu receive] using paths
  exact received4_echo_encoded cfg valid engine.codec obligations.codec queued sending queuedTtl queuedPaths

#print axioms Obligations.echo4_wire_contract_after_receive

end IpSpec.Interface

