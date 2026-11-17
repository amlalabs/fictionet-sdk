import DhcpEngineSpec.Satisfiable
import DhcpEngineSpec.ClientSemantic

namespace DhcpEngineSpec.ClientRunSemantics

open Satisfiable

set_option maxRecDepth 4096

def renewalPayload : Dhcp.Bytes :=
  [1, 1, 6, 0, 0x12, 0x34, 0x56, 0x78, 0, 0, 0, 0, 192, 0, 2, 10] ++
    List.replicate 12 0 ++ [2, 0, 0, 0, 0, 1] ++ List.replicate 202 0 ++
    Dhcp.cookie ++ [53, 1, 3, 57, 2, 2, 64, 255]

def renewalReading : Dhcp.Reading :=
  (Dhcp.decode renewalPayload).toOption.getD
    ⟨Dhcp.Examples.discoverMessage, [], []⟩

def renewalMessage : Dhcp.Message := renewalReading.msg

def renewalSend : Send := {
  message := {
    msgType := .request
    htype := 1
    hwAddr := [2, 0, 0, 0, 0, 1]
    xid := 0x12345678
    ciaddr := 0xc000020a
    maximumSize := some 576 }
  dest := { srcIp := some 0xc000020a, dstIp := 0xc0000201, dstPort := 67 } }

def leaseSeconds (l : Lease) : Dhcp.Lease := {
  addr := l.configuration.address
  server := l.server
  t1 := l.t1.map (· / 1000)
  t2 := l.t2.map (· / 1000)
  expiry := l.expires.map (· / 1000) }

/-- The protocol state at the concrete witness's BOUND observation.
The acquisition and renewal clocks are expressed in seconds. -/
def bound : Dhcp.ClientState := {
  phase := .bound
  xid := cBound.xid
  sentAt := cBound.requestAt / 1000
  processStartedAt := cBound.startedAt / 1000
  discoverSecs := cBound.discoverSecs
  discoverDst := cBound.discoverDestination
  offers := []
  chosen := none
  lease := cBound.lease.map leaseSeconds
  remembered := cBound.remembered.map leaseSeconds
  informAddr := cBound.informAddress
  unicastLeft := 0
  lastDst := 0xffffffff
  broadcastTried := true
  clientId := exampleClient.clientId
  noReuse := if cBound.rebootRejected then (cBound.remembered.map (·.configuration.address)).toList else [] }

def renewing : Dhcp.ClientState :=
  { bound with
    phase := .renewing
    xid := renewalMessage.xid
    sentAt := 1800
    processStartedAt := 1800 }

private theorem renewal_conforms : Dhcp.Conforms renewalPayload renewalMessage := by
  refine ⟨renewalReading, ?_, rfl, ?_⟩
  · with_unfolding_all rfl
  · decide +kernel

private theorem renewal_send_must :
    Dhcp.ClientSendMust 1 [2, 0, 0, 0, 0, 1]
      (.requestRenewing 0xc000020a 0xc0000201) renewalMessage := by
  unfold Dhcp.ClientSendMust
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals try decide +kernel
  intro c
  unfold Dhcp.clientOptionRule Dhcp.Req.mustHold
  split <;> decide +revert +kernel

/-- The request is exactly the one emitted by the example's actual
client step, and its wire reading means that same engine message. -/
theorem renewal_engine_send :
    clientStep exampleClient exampleEntropy cBound (.tick 1800000) =
      (.consumed, cRenewing) ∧
    cRenewing.outputs.getLast? = some (.send renewalSend) ∧
    Interface.ofWire renewalMessage = some renewalSend.message ∧
    Interface.ClientDatagram renewalSend.message renewalSend.dest
      ⟨renewalPayload, renewalSend.dest.toWire⟩ := by
  refine ⟨client_tick, client_run_outputs.2.2.2.2, ?_,
    clientDatagram_of_check (by decide +kernel)⟩
  decide +kernel

/-- RFC 2131 section 4.4.5 and Table 5 for the concrete witness's first
renewal. This is the full protocol step contract, including elapsed
seconds, encoding, destination, expiry and timer requirements. -/
theorem renewal_protocol_step :
    Dhcp.ClientStepOk 1 [2, 0, 0, 0, 0, 1] none bound (.timeT1 1800) renewing
      [(.requestRenewing 0xc000020a 0xc0000201, renewalMessage,
        renewalPayload, renewalSend.dest.toWire)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Dhcp.ClientStep.renew bound (leaseSeconds candidateLease) 1800 renewalMessage
      rfl rfl
  · unfold Dhcp.ClientExpiryMust
    intro l x _ hl hx late
    have lease : bound.lease = some (leaseSeconds candidateLease) := rfl
    rw [lease] at hl
    cases hl
    have expiry : (leaseSeconds candidateLease).expiry = some 3600 := rfl
    rw [expiry] at hx
    cases hx
    change 3600 ≤ 1800 at late
    omega
  · constructor
    · intro l t _ _ _ _ _
      decide
    · intro l t phase
      cases phase
  · intro x hx
    rw [List.mem_singleton] at hx
    subst x
    refine ⟨renewal_send_must, renewal_conforms, ?_, ?_, by decide +kernel, ?_,
      Or.inl (by decide +kernel)⟩
    · unfold Dhcp.ClientDestOk
      decide +kernel
    · exact Dhcp.Interface.datagramSize_of_conforms _ rfl renewal_conforms
    · intro phase
      rcases phase with phase | phase | phase | phase <;> cases phase

/-- The protocol renewal snapshot uses the clocks, identity and lease
actually present in the resulting engine state. -/
theorem renewal_snapshot :
    renewing.xid = cRenewing.xid ∧
    renewing.sentAt = cRenewing.requestAt / 1000 ∧
    renewing.processStartedAt = cRenewing.startedAt / 1000 ∧
    renewing.lease = cRenewing.lease.map leaseSeconds := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

#print axioms renewal_engine_send
#print axioms renewal_protocol_step
#print axioms renewal_snapshot

def sessionConfig : ClientConfig :=
  { exampleClient with clientId := some [1, 2], prl := some [1, 3] }

def sessionDiscovery : ClientState := {
  phase := .selecting
  xid := 0x12345678
  tries := 1 }

def sessionOffer : Message := {
  msgType := .offer
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  xid := 0x12345678
  yiaddr := 0xc000020a
  serverId := some 0xc0000201
  leaseTime := some (.seconds 3600)
  clientId := some [1, 2] }

def sessionRequest : ClientState :=
  { (emitClient sessionConfig sessionDiscovery .discover) with
    phase := .requesting
    chosen := some sessionOffer }

def sessionDiscoverPayload : Dhcp.Bytes :=
  ethernetPayload 1 true [0, 0, 0, 0]
    [53, 1, 1, 55, 2, 1, 3, 57, 2, 2, 64, 61, 2, 1, 2, 255]

def sessionRequestPayload : Dhcp.Bytes :=
  ethernetPayload 1 true [0, 0, 0, 0]
    [53, 1, 3, 54, 4, 192, 0, 2, 1, 50, 4, 192, 0, 2, 10,
      55, 2, 1, 3, 57, 2, 2, 64, 61, 2, 1, 2, 255]

private def packetMessage (payload : Dhcp.Bytes) : Dhcp.Message :=
  ((Dhcp.decode payload).toOption.getD ⟨Dhcp.Examples.discoverMessage, [], []⟩).msg

def sessionEmissions : List (ClientState × ClientSend × Dhcp.Message) :=
  [(sessionDiscovery, .discover, packetMessage sessionDiscoverPayload),
   (sessionRequest, .select sessionOffer, packetMessage sessionRequestPayload)]

/-- The cross-message rule is exercised with an actual nonempty client
identifier and parameter list on discovery and the selecting request.
These are the engine's own semantic messages and their wire readings;
this finite emission example is not a universal run-refinement claim. -/
theorem nonempty_session :
    Dhcp.ClientSessionMust (sessionEmissions.map (·.2.2)) ∧
    (packetMessage sessionDiscoverPayload).opts 61 = some [1, 2] ∧
    (packetMessage sessionRequestPayload).opts 61 = some [1, 2] ∧
    (packetMessage sessionDiscoverPayload).opts 55 = some [1, 3] ∧
    (packetMessage sessionRequestPayload).opts 55 = some [1, 3] := by
  refine ⟨ClientSemantic.session_of_client_emissions sessionConfig sessionEmissions ?_ ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro emission member
    simp [sessionEmissions] at member
    rcases member with rfl | rfl
    · apply Interface.Means.of_ofWire
      decide +kernel
    · apply Interface.Means.of_ofWire
      decide +kernel
  · intro i j before hi hj _
    have left : i = 0 := by simp only [sessionEmissions, List.length_cons, List.length_nil] at hi hj; omega
    have right : j = 1 := by simp only [sessionEmissions, List.length_cons, List.length_nil] at hi hj; omega
    subst i j
    rfl

#print axioms nonempty_session

def sessionDiscoverSend : Send :=
  ⟨clientMessage sessionConfig sessionDiscovery .discover,
    clientDestination sessionConfig sessionDiscovery .discover⟩

def sessionSelectSend : Send :=
  ⟨clientMessage sessionConfig sessionRequest (.select sessionOffer),
    clientDestination sessionConfig sessionRequest (.select sessionOffer)⟩

/-- Both nonempty-identity session messages are actually encodable by
the same example client's send function under a sound configuration. -/
theorem nonempty_session_delivery :
    sessionConfig.Sound ∧
    ((client sessionConfig).send sessionDiscoverSend).isSome ∧
    ((client sessionConfig).send sessionSelectSend).isSome := by
  refine ⟨?_, clientSend_complete codec_obligations
    ⟨⟨sessionDiscoverPayload, sessionDiscoverSend.dest.toWire⟩, ?_⟩,
    clientSend_complete codec_obligations
    ⟨⟨sessionRequestPayload, sessionSelectSend.dest.toWire⟩, ?_⟩⟩
  · rcases exampleClient_sound with ⟨a, _, hardware, size, attempts, backoff, recommended,
      xid, _, defaults, offers, outputs⟩
    refine ⟨a, ?_, hardware, size, attempts, backoff, recommended,
      xid, ?_, defaults, offers, outputs⟩
    · intro _
      rfl
    · intro id equality
      cases equality
      decide
  · exact clientDatagram_of_check (b := sessionDiscoverPayload) (by decide +kernel)
  · exact clientDatagram_of_check (b := sessionRequestPayload) (by decide +kernel)

#print axioms nonempty_session_delivery

end DhcpEngineSpec.ClientRunSemantics
