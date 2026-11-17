import IpEchoContextEncoded4
import IpEchoRebuiltContext4

namespace IpSpec.Interface

open FictionetSpec.Ip

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Reassembled Echo requests use the actual rebuilt datagram meaning and
the received zero-fragment option semantics. Encoding the reply discharges
the same full wire contract as an unfragmented request. -/
theorem rebuilt4_echo_encoded (cfg : Config) (valid : cfg.Valid)
    (codec : FictionetSpec.Ip.Interface.Codec) (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (queued sending : Machine) (ttl : Ttl.Valid queued) (paths : PathMtuRowsValid cfg queued)
    (receivedAt : Nat) (p0 : Bytes) (broadcast : Bool) (specific : Bytes)
    (wellFormed : WellFormed4 p0) (addressed : Addressed4 cfg p0 broadcast) (clean : Clean4 p0)
    (n ecn : Nat) (payload : Bytes) (length : payload.length = n)
    (sized : v4Ihl p0 * 4 + n ≤ 65535) (codeBound : ecn < 4)
    (chosen : SpecDest cfg false (destination4 (reassembledEcn4 (header4 p0) n ecn)) (some specific))
    (accepted : ValidIcmp (control4 (stampHeader4 receivedAt (some specific)
      (reassembledEcn4 (header4 p0) n ecn)) payload true (some specific)))
    (code : BitVec 8) (id sq : BitVec 16) (data body bytes : Bytes)
    (message : icmp4Message payload = .echo code id sq data)
    (replyable : singleHost4 cfg (source4 (reassembledEcn4 (header4 p0) n ecn)) = true)
    (encoded : encodeIcmp codec (echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (reassembledEcn4 (header4 p0) n ecn))
        payload true (some specific)) specific id sq data) = some body)
    (emits : Emits4 sending ((echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (reassembledEcn4 (header4 p0) n ecn))
        payload true (some specific)) specific id sq data).request body) bytes)
    (hop : Bytes) (routes : List Route)
    (route : IcmpRoute cfg sending (echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (reassembledEcn4 (header4 p0) n ecn))
        payload true (some specific)) specific id sq data) hop routes) :
    let header := reassembledEcn4 (header4 p0) n ecn
    let c := control4 (stampHeader4 receivedAt (some specific) header) payload true (some specific)
    ipv4Meaning (header ++ payload) = some (Reassembly4.rebuilt p0 n ecn payload) ∧
      EchoReplyFor (addr4 specific)
        (some (min 65535 (emtuS4 cfg queued specific (returnRoute4 c).1 0)))
        (Reassembly4.rebuilt p0 n ecn payload)
        (emittedMeaning4 sending ((echoReply4 cfg queued c specific id sq data).request body) bytes) := by
  obtain ⟨meaning, received, long, exactHeader, clear, framed, sourceRoutes, closed⟩ :=
    received4_rebuilt_routes cfg valid receivedAt p0 broadcast specific wellFormed addressed clean
      n ecn payload length sized codeBound chosen accepted
  refine ⟨meaning, echo4_context_encoded cfg valid codec contract queued sending ttl paths _ _ specific
    _ receivedAt received long exactHeader clear rfl framed sourceRoutes closed code id sq data body bytes
      message ?_ encoded emits hop routes route⟩
  change singleHost4 cfg (source4 (stampHeader4 receivedAt (some specific)
    (reassembledEcn4 (header4 p0) n ecn))) = true
  rw [(stamp_addresses receivedAt _ _ long).1]
  exact replyable

#print axioms rebuilt4_echo_encoded

/-- Quantify the encoded reply contract over the actual zero-fragment
header, reconstructed payload, codec output and IP emission. -/
def RebuiltEcho4WireContract (cfg : Config) (codec : FictionetSpec.Ip.Interface.Codec)
    (queued sending : Machine) : Prop :=
  ∀ (receivedAt : Nat) (p0 : Bytes) (broadcast : Bool) (specific : Bytes),
    WellFormed4 p0 → Addressed4 cfg p0 broadcast → Clean4 p0 →
    ∀ (n ecn : Nat) (payload : Bytes), payload.length = n →
    v4Ihl p0 * 4 + n ≤ 65535 → ecn < 4 →
    SpecDest cfg false (destination4 (reassembledEcn4 (header4 p0) n ecn)) (some specific) →
    ValidIcmp (control4 (stampHeader4 receivedAt (some specific)
      (reassembledEcn4 (header4 p0) n ecn)) payload true (some specific)) →
    ∀ (code : BitVec 8) (id sq : BitVec 16) (data body bytes : Bytes),
    icmp4Message payload = .echo code id sq data →
    singleHost4 cfg (source4 (reassembledEcn4 (header4 p0) n ecn)) = true →
    encodeIcmp codec (echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (reassembledEcn4 (header4 p0) n ecn))
        payload true (some specific)) specific id sq data) = some body →
    Emits4 sending ((echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (reassembledEcn4 (header4 p0) n ecn))
        payload true (some specific)) specific id sq data).request body) bytes →
    ∀ (hop : Bytes) (routes : List Route),
    IcmpRoute cfg sending (echoReply4 cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (reassembledEcn4 (header4 p0) n ecn))
        payload true (some specific)) specific id sq data) hop routes →
    let header := reassembledEcn4 (header4 p0) n ecn
    let c := control4 (stampHeader4 receivedAt (some specific) header) payload true (some specific)
    ipv4Meaning (header ++ payload) = some (Reassembly4.rebuilt p0 n ecn payload) ∧
      EchoReplyFor (addr4 specific)
        (some (min 65535 (emtuS4 cfg queued specific (returnRoute4 c).1 0)))
        (Reassembly4.rebuilt p0 n ecn payload)
        (emittedMeaning4 sending ((echoReply4 cfg queued c specific id sq data).request body) bytes)

theorem Obligations.rebuilt_echo4_wire_contract {State : Type} {engine : Engine State}
    (obligations : Obligations engine) (cfg : Config) (state : State)
    (reachable : engine.Reachable cfg state) (sending : Machine) :
    RebuiltEcho4WireContract cfg engine.codec (engine.view state) sending := by
  have valid := (obligations.reachable_ready cfg reachable).1
  exact rebuilt4_echo_encoded cfg valid engine.codec obligations.codec (engine.view state) sending
    (obligations.ttl_valid cfg state reachable) (obligations.pathMtu_valid cfg reachable)

/-- Receive4.finish queues its actual reassembled ICMP control in a machine
whose numeric sending invariants follow from the reachable input state. -/
theorem Obligations.rebuilt_echo4_wire_contract_after_receive {State : Type} {engine : Engine State}
    (obligations : Obligations engine) (cfg : Config) (state : State)
    (reachable : engine.Reachable cfg state) (queued sending : Machine) (p : Bytes) (broadcast : Bool)
    (receive : Receive4 cfg (engine.view state) p broadcast queued) :
    RebuiltEcho4WireContract cfg engine.codec queued sending := by
  have valid := (obligations.reachable_ready cfg reachable).1
  have ttl := obligations.ttl_valid cfg state reachable
  have paths := obligations.pathMtu_valid cfg reachable
  have ttlSame := Ttl.receive4_ttl receive
  have queuedTtl : Ttl.Valid queued := by simpa only [Ttl.Valid, ttlSame] using ttl
  have queuedPaths : PathMtuRowsValid cfg queued := by
    simpa only [PathMtuRowsValid, receive4_pathMtu receive] using paths
  exact rebuilt4_echo_encoded cfg valid engine.codec obligations.codec queued sending queuedTtl queuedPaths

#print axioms Obligations.rebuilt_echo4_wire_contract
#print axioms Obligations.rebuilt_echo4_wire_contract_after_receive

end IpSpec.Interface
