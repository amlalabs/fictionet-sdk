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

def protocolLease (l : Lease) : Dhcp.Lease := {
  addr := l.configuration.address
  server := l.server
  t1 := l.t1
  t2 := l.t2
  expiry := l.expires }

private theorem wire_lease_fields {w : Dhcp.Message} {m : Message}
    (parsed : Interface.ofWire w = some m) :
    w.yiaddr = m.yiaddr ∧ w.serverId = m.serverId ∧
    w.durationOpt 51 = m.leaseTime ∧ w.durationOpt 58 = m.renewalTime ∧
    w.durationOpt 59 = m.rebindingTime := by
  cases kind : w.msgType with
  | none => simp [Interface.ofWire, kind] at parsed
  | some t =>
    simp only [Interface.ofWire, kind, Option.map_some, Option.some.injEq] at parsed
    exact ⟨congrArg Message.yiaddr parsed, congrArg Message.serverId parsed,
      congrArg Message.leaseTime parsed, congrArg Message.renewalTime parsed,
      congrArg Message.rebindingTime parsed⟩

private theorem wire_parameters {w : Dhcp.Message} {m : Message}
    (parsed : Interface.ofWire w = some m) : m.parameters = Interface.parametersOfWire w := by
  cases kind : w.msgType with
  | none => simp [Interface.ofWire, kind] at parsed
  | some t =>
    simp only [Interface.ofWire, kind, Option.map_some, Option.some.injEq] at parsed
    exact (congrArg Message.parameters parsed).symm

private theorem ltT_add_origin (origin : Nat) (a b : Option Nat) :
    Dhcp.ltT (a.map (origin + ·)) (b.map (origin + ·)) = Dhcp.ltT a b := by
  cases a <;> cases b <;> simp [Dhcp.ltT]

/-- Every coherent lease accepted by the engine meets the protocol's
lease contract for its actual wire ACK, including explicit timers,
fractional defaults and infinity. -/
theorem leaseFrom_refines {origin : Nat} {w : Dhcp.Message} {m : Message} {l : Lease}
    (parsed : Interface.ofWire w = some m) (accepted : leaseFrom origin m = some l) :
    Dhcp.LeaseFrom origin w (protocolLease l) := by
  obtain ⟨address, serverId, duration, first, second⟩ := wire_lease_fields parsed
  have parameters := wire_parameters parsed
  cases requested : m.leaseTime with
  | none => simp [leaseFrom, requested] at accepted
  | some d =>
    cases server : m.serverId with
    | none => simp [leaseFrom, server] at accepted
    | some sid =>
      simp only [leaseFrom, requested, server, bind, Option.bind, pure] at accepted
      split at accepted
      · cases accepted
      · rename_i allowed
        cases accepted
        simp only [Bool.not_or, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_true, not_or, Bool.not_eq_false] at allowed
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact address.symm
        · rw [serverId, server]
          rfl
        · have usable := allowed.1
          unfold usableAddress at usable
          rw [parameters, Interface.subnetMask_parametersOfWire, ← address] at usable
          exact usable
        · rw [duration, requested]
          cases d <;> simp [protocolLease, deadline]
        · intro timer supplied
          rw [first, supplied] at *
          cases timer <;> rfl
        · intro timer supplied
          rw [second, supplied] at *
          cases timer <;> rfl
        · have coherent :
              (Dhcp.ltT (relativeTimer d m.renewalTime 1 2) (relativeTimer d m.rebindingTime 7 8) &&
                Dhcp.ltT (relativeTimer d m.rebindingTime 7 8) (deadline 0 d) ||
              d == .infinity && (relativeTimer d m.renewalTime 1 2).isNone &&
                (relativeTimer d m.rebindingTime 7 8).isNone) = true := by
            cases h :
                (Dhcp.ltT (relativeTimer d m.renewalTime 1 2) (relativeTimer d m.rebindingTime 7 8) &&
                  Dhcp.ltT (relativeTimer d m.rebindingTime 7 8) (deadline 0 d) ||
                d == .infinity && (relativeTimer d m.renewalTime 1 2).isNone &&
                  (relativeTimer d m.rebindingTime 7 8).isNone) <;> simp_all
          simp only [Bool.or_eq_true, Bool.and_eq_true] at coherent
          rcases coherent with ordered | infinite
          · apply Or.inl
            simpa only [protocolLease, ltT_add_origin] using ordered
          · apply Or.inr
            cases d <;> simp_all [protocolLease, deadline]

#print axioms leaseFrom_refines

/-- The engine's actual fuzz keeps explicit wire timers unchanged and
keeps missing default timers strictly ordered below the same expiry. -/
theorem fuzzLease_refines {origin : Nat} {w : Dhcp.Message} {m : Message} {l : Lease}
    (parsed : Interface.ofWire w = some m)
    (valid : Dhcp.LeaseFrom origin w (protocolLease l)) (r : Entropy) (index : Nat) :
    Dhcp.LeaseFrom origin w (protocolLease (fuzzLease m r index l)) := by
  cases first : l.t1 <;> cases second : l.t2 <;> cases expiry : l.expires
  all_goals try (simpa only [fuzzLease, first, second, expiry] using valid)
  rename_i firstAt secondAt expiresAt
  have ordered : firstAt < secondAt ∧ secondAt < expiresAt := by
    simpa [protocolLease, Dhcp.LeaseTimesOk, Dhcp.ltT,
      first, second, expiry] using valid.2.2.2.2.2.2
  let radius := min (secondAt - firstAt) (expiresAt - secondAt) / 4
  let fuzz := if radius == 0 then 0 else (r.bounded index (radius - 1)).val
  have minimumPositive : 0 < min (secondAt - firstAt) (expiresAt - secondAt) := by omega
  have radiusBound : radius ≤ min (secondAt - firstAt) (expiresAt - secondAt) :=
    Nat.div_le_self _ _
  have small : fuzz < secondAt - firstAt ∧ fuzz < expiresAt - secondAt := by
    by_cases zero : radius = 0
    · simp only [fuzz, zero, beq_self_eq_true, ↓reduceIte]
      omega
    · have draw := (r.bounded index (radius - 1)).isLt
      have positive : 0 < radius := by omega
      have left := Nat.min_le_left (secondAt - firstAt) (expiresAt - secondAt)
      have right := Nat.min_le_right (secondAt - firstAt) (expiresAt - secondAt)
      simp only [fuzz, beq_iff_eq, zero, ↓reduceIte]
      omega
  obtain ⟨_, _, _, wireFirst, wireSecond⟩ := wire_lease_fields parsed
  rcases valid with ⟨address, server, usable, duration, explicitFirst, explicitSecond, _⟩
  simp only [fuzzLease, first, second, expiry]
  change Dhcp.LeaseFrom origin w
    (protocolLease { l with
      t1 := some (firstAt + if m.renewalTime.isNone then fuzz else 0)
      t2 := some (secondAt + if m.rebindingTime.isNone then fuzz else 0)
      expires := some expiresAt })
  refine ⟨address, server, usable, ?_, ?_, ?_, ?_⟩
  · simpa only [protocolLease, expiry] using duration
  · intro timer supplied
    have raw : m.renewalTime = some timer := by rw [← wireFirst]; exact supplied
    simpa [protocolLease, raw, first] using explicitFirst timer supplied
  · intro timer supplied
    have raw : m.rebindingTime = some timer := by rw [← wireSecond]; exact supplied
    simpa [protocolLease, raw, second] using explicitSecond timer supplied
  · apply Or.inl
    simp only [protocolLease, Dhcp.ltT, decide_eq_true_eq]
    constructor <;> repeat' split <;> omega

/-- Compose the universal input/lease bridge with the same engine's
entropy-driven adjustment of absent default timers. -/
theorem accepted_ack_lease_refines {origin : Nat} {w : Dhcp.Message} {m : Message} {l : Lease}
    (parsed : Interface.ofWire w = some m) (accepted : leaseFrom origin m = some l)
    (r : Entropy) (index : Nat) :
    Dhcp.LeaseFrom origin w (protocolLease (fuzzLease m r index l)) :=
  fuzzLease_refines parsed (leaseFrom_refines parsed accepted) r index

#print axioms fuzzLease_refines
#print axioms accepted_ack_lease_refines

/-- The protocol state at the concrete witness's BOUND observation.
The acquisition and renewal clocks are expressed in milliseconds. -/
def bound : Dhcp.ClientState := {
  phase := .bound
  xid := cBound.xid
  sentAt := cBound.requestAt
  processStartedAt := cBound.startedAt
  discoverSecs := cBound.discoverSecs
  discoverDst := cBound.discoverDestination
  offers := []
  chosen := none
  lease := cBound.lease.map protocolLease
  remembered := cBound.remembered.map protocolLease
  informAddr := cBound.informAddress
  unicastLeft := 0
  lastDst := 0xffffffff
  broadcastTried := true
  clientId := exampleClient.clientId
  htype := exampleClient.htype
  hw := exampleClient.hwAddr
  -- The run has no DHCPNAK (`cBound.rebootRejected` is false): no address is rejected.
  noReuse := [] }

def renewing : Dhcp.ClientState :=
  { bound with
    phase := .renewing
    xid := renewalMessage.xid
    sentAt := 1800000
    processStartedAt := 1800000 }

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
    Dhcp.ClientStepOk 1 [2, 0, 0, 0, 0, 1] none bound (.timeT1 1800000) renewing
      [(.requestRenewing 0xc000020a 0xc0000201, renewalMessage,
        renewalPayload, renewalSend.dest.toWire)] := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact Dhcp.ClientStep.renew bound (protocolLease candidateLease) 1800000 renewalMessage
      rfl rfl
  · unfold Dhcp.ClientExpiryMust
    intro l x _ hl hx late
    have lease : bound.lease = some (protocolLease candidateLease) := rfl
    rw [lease] at hl
    cases hl
    have expiry : (protocolLease candidateLease).expiry = some 3600000 := rfl
    rw [expiry] at hx
    cases hx
    change 3600000 ≤ 1800000 at late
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
    renewing.sentAt = cRenewing.requestAt ∧
    renewing.processStartedAt = cRenewing.startedAt ∧
    renewing.lease = cRenewing.lease.map protocolLease := by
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
