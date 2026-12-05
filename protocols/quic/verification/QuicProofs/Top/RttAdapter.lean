module

public import QuicProofs.Effect.RttAck
public import QuicProofs.Effect.RttTimers
public import RttAdapter

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core QuicRttProofs RttAdapter

namespace QuicRttAdapter

def encodeConfig (cfg : RttSpec.Quic.Config) : fictionet_proto_quic.rtt.Config :=
  fictionet_proto_quic.rtt.Config.mk (word .U64 cfg.initialRtt) (word .U64 cfg.granularity)

def encodeState (before : RttSpec.Quic.State) : fictionet_proto_quic.rtt.Quic :=
  fictionet_proto_quic.rtt.Quic.mk before.sampled (word .U64 before.latest) (word .U64 before.minimum)
    (word .U64 before.smoothed) (word .U64 before.variation) (word .U8 before.count)

def encodeSpace : RttSpec.Quic.Space → fictionet_proto_quic.rtt.Space
  | .initial => .Initial
  | .handshake => .Handshake
  | .application => .Application

def encodeChoice (policies : RttSpec.Quic.Choice) : fictionet_proto_quic.rtt.Choice :=
  fictionet_proto_quic.rtt.Choice.mk policies.ignoreInitialDelay policies.skipUndercut

def encodePacket (record : RttSpec.Quic.Packet) : U64 × fictionet_proto_quic.rtt.Packet :=
  (word .U64 record.number,
    fictionet_proto_quic.rtt.Packet.mk (word .U64 record.path) (word .U64 record.sentAt) record.eliciting)

def encodeKeys : Bool → fictionet_proto_quic.rtt.Keys
  | false => .Available
  | true => .Awaited

def encodeConfirmation : Bool → fictionet_proto_quic.rtt.Confirmation
  | false => .Unconfirmed
  | true => .Confirmed

def encodeRole : Bool → fictionet_proto_quic.rtt.Role
  | true => .Client
  | false => .Server

def encodePeerValidation : Bool → fictionet_proto_quic.rtt.PeerValidation
  | false => .Pending
  | true => .Complete

theorem keys_roundtrip (delayed : Bool) : QuicRttAck.keysView (encodeKeys delayed) = delayed := by
  cases delayed <;> rfl

theorem confirmation_roundtrip (confirmed : Bool) :
    QuicRttAck.confirmationView (encodeConfirmation confirmed) = confirmed := by
  cases confirmed <;> rfl

theorem role_roundtrip (client : Bool) : QuicRttAck.clientView (encodeRole client) = client := by
  cases client <;> rfl

theorem peer_validation_roundtrip (validated : Bool) :
    QuicRttAck.peerValidationView (encodePeerValidation validated) = validated := by
  cases validated <;> rfl

def encodeAck (ack : RttSpec.Quic.Ack) : Option (Σ N : Usize, fictionet_proto_quic.rtt.Ack N) :=
  match encodeRows (ack.newly.map encodePacket) with
  | some ⟨_, newly⟩ =>
    some ⟨_, fictionet_proto_quic.rtt.Ack.mk (encodeSpace ack.space) (word .U64 ack.path)
      (word .U64 ack.largest) newly (word .U64 ack.receivedAt) (word .U64 ack.processedAt)
      (encodeKeys ack.delayedForKeys) (encodeConfirmation ack.confirmed) (word .U128 ack.delay)
      (word .U64 ack.maxAckDelay) (encodeRole ack.client) (encodePeerValidation ack.peerValidated)⟩
  | none => none

def encodeCandidates (candidates : List RttSpec.Quic.TimerCandidate) :
    Option (table.Table fictionet_proto_quic.rtt.Space U64 3#usize) :=
  if fits : candidates.length ≤ 3 then
    some (table.Table.mk (Aeneas.Std.Array.from (
      candidates.map (fun candidate => some (encodeSpace candidate.space, word .U64 candidate.lastSent)) ++
        List.replicate (3-candidates.length) none) (by
          simp only [List.length_append, List.length_map, List.length_replicate]
          change candidates.length + (3-candidates.length) = 3
          omega)))
  else none

def implementation : RttSpec.QuicImplementation where
  check cfg := fromResult (fun result => result.map config) none
    (fictionet_proto_quic.rtt.Config.new (word .U64 cfg.initialRtt) (word .U64 cfg.granularity))
  initial cfg := fromResult state {} (fictionet_proto_quic.rtt.Quic.new (encodeConfig cfg.val))
  receive before policies ack :=
    match encodeAck ack with
    | none => before
    | some ⟨_, view⟩ => fromResult state {}
      (fictionet_proto_quic.rtt.Quic.receive (encodeState before) (encodeChoice policies) view)
  refreshMinimum before newest := fromResult state {}
    (fictionet_proto_quic.rtt.Quic.refresh_minimum (encodeState before) (word .U64 newest))
  pto cfg before numberSpace confirmed cap idle start :=
    fromResult RttProofs.outcome (.lifetime idle)
      (fictionet_proto_quic.rtt.Quic.pto (encodeState before) (encodeConfig cfg.val) (encodeSpace numberSpace)
        confirmed (word .U64 cap) (word .U64 idle) (word .U64 start))
  expire before := fromResult state {} (fictionet_proto_quic.rtt.Quic.expire (encodeState before))
  discardKeys before := fromResult state {} (fictionet_proto_quic.rtt.Quic.discard_keys (encodeState before))
  arm cfg before confirmed cap loss candidates idle :=
    match encodeCandidates candidates with
    | none => none
    | some storage => fromResult (fun result => result.map QuicRttTimers.outcome) none
      (fictionet_proto_quic.rtt.Quic.arm (encodeState before) (encodeConfig cfg.val) confirmed (word .U64 cap)
        (loss.map (word .U64)) storage (word .U64 idle))
  ackDelayMillis exponent field := fromResult (fun result => result.map (·.val)) none
    (fictionet_proto_quic.rtt.decode_ack_delay (word .U8 exponent) (word .U64 field))

theorem config_roundtrip (cfg : RttSpec.Quic.Config)
    (initial : cfg.initialRtt < RttSpec.clockLimit) (granularity : cfg.granularity < RttSpec.clockLimit) :
    config (encodeConfig cfg) = cfg := by
  cases cfg
  simp_all [encodeConfig, config, word_val, RttSpec.clockLimit, Nat.mod_eq_of_lt]

theorem state_roundtrip (before : RttSpec.Quic.State) (bounded : before.Bounded) :
    state (encodeState before) = before := by
  simp only [RttSpec.Quic.State.Bounded] at bounded
  have countFits : before.count < 2^8 := by omega
  cases before
  simp_all [encodeState, state, word_val, RttSpec.clockLimit, Nat.mod_eq_of_lt]

theorem space_roundtrip (numberSpace : RttSpec.Quic.Space) : space (encodeSpace numberSpace) = numberSpace := by
  cases numberSpace <;> rfl

theorem choice_roundtrip (policies : RttSpec.Quic.Choice) : choice (encodeChoice policies) = policies := by
  cases policies
  rfl

theorem packet_roundtrip (record : RttSpec.Quic.Packet)
    (number : record.number < RttSpec.clockLimit) (path : record.path < RttSpec.clockLimit)
    (sent : record.sentAt < RttSpec.clockLimit) :
    packet (encodePacket record).1 (encodePacket record).2 = record := by
  cases record
  simp_all [encodePacket, packet, word_val, RttSpec.clockLimit, Nat.mod_eq_of_lt]

private theorem packets_roundtrip {N : Usize} (source : List RttSpec.Quic.Packet)
    (storage : table.Table U64 fictionet_proto_quic.rtt.Packet N)
    (rows : storage.rows.val = (source.map encodePacket).map some)
    (fits : ∀ p ∈ source, p.number < RttSpec.clockLimit ∧
      p.path < RttSpec.clockLimit ∧ p.sentAt < RttSpec.clockLimit) :
    QuicRttAck.packetRows storage.rows.val = source := by
  unfold QuicRttAck.packetRows
  rw [rows]
  simp only [List.filterMap_map, Function.comp_def, Option.map_some, List.filterMap_eq_map']
  calc
    source.map (fun p => packet (encodePacket p).1 (encodePacket p).2) = source.map id := by
      apply List.map_congr_left
      intro p member
      exact packet_roundtrip p (fits p member).1 (fits p member).2.1 (fits p member).2.2
    _ = source := List.map_id source

theorem ack_encoding (ack : RttSpec.Quic.Ack) (fits : ack.Representable) :
    ∃ N view, encodeAck ack = some ⟨N, view⟩ ∧ QuicRttAck.observation view = ack := by
  simp only [RttSpec.Quic.Ack.Representable] at fits
  have newlyLength : ack.newly.length < RttSpec.bufferLimit := by simp_all only
  have newlyFits : ∀ p ∈ ack.newly, p.number < RttSpec.clockLimit ∧
      p.path < RttSpec.clockLimit ∧ p.sentAt < RttSpec.clockLimit := by simp_all
  obtain ⟨N, newly, hn, hnv⟩ := rows_encoding (ack.newly.map encodePacket)
    (by simpa only [List.length_map] using newlyLength)
  let view : fictionet_proto_quic.rtt.Ack N :=
    fictionet_proto_quic.rtt.Ack.mk (encodeSpace ack.space) (word .U64 ack.path)
      (word .U64 ack.largest) newly (word .U64 ack.receivedAt) (word .U64 ack.processedAt)
      (encodeKeys ack.delayedForKeys) (encodeConfirmation ack.confirmed) (word .U128 ack.delay)
      (word .U64 ack.maxAckDelay) (encodeRole ack.client) (encodePeerValidation ack.peerValidated)
  refine ⟨N, view, ?_, ?_⟩
  · simp only [encodeAck, hn, view]
  · have newlyRound := packets_roundtrip ack.newly newly hnv newlyFits
    cases ack
    simp_all [view, QuicRttAck.observation, word_val, space_roundtrip, keys_roundtrip,
      confirmation_roundtrip, role_roundtrip, peer_validation_roundtrip,
      RttSpec.clockLimit, Nat.mod_eq_of_lt]

theorem candidates_encoding (candidates : List RttSpec.Quic.TimerCandidate)
    (lengthFits : candidates.length ≤ 3)
    (times : ∀ candidate ∈ candidates, candidate.lastSent < RttSpec.clockLimit) :
    ∃ storage, encodeCandidates candidates = some storage ∧
      QuicRttTimers.candidateRows storage.rows.val = candidates := by
  simp only [encodeCandidates, lengthFits, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  simp only [QuicRttTimers.candidateRows, Aeneas.Std.Array.from_val,
    List.filterMap_append, List.filterMap_map, Function.comp_def, List.filterMap_replicate, Option.map_none,
    Option.map_some, List.filterMap_eq_map', List.append_nil]
  calc
    candidates.map (fun c => ⟨space (encodeSpace c.space), (word .U64 c.lastSent).val⟩) = candidates.map id := by
      apply List.map_congr_left
      intro c member
      have time : (word .U64 c.lastSent).val = c.lastSent := by
        simp only [word_val]
        exact Nat.mod_eq_of_lt (times c member)
      cases c
      simp only [space_roundtrip, time, id_eq]
    _ = candidates := List.map_id candidates

theorem quic_receive (before : RttSpec.Quic.State) (policies : RttSpec.Quic.Choice)
    (ack : RttSpec.Quic.Ack) (bounded : before.Bounded) (fits : ack.Representable) :
    implementation.receive before policies ack = RttSpec.Quic.receive before policies ack := by
  obtain ⟨N, view, he, hv⟩ := ack_encoding ack fits
  obtain ⟨result, hr, hrv⟩ := TableProofs.ok_of_spec
    (QuicRttAck.receive_spec (encodeState before) (encodeChoice policies) view)
  simpa only [implementation, he, hr, fromResult_ok, state_roundtrip before bounded,
    choice_roundtrip, hv] using hrv

theorem quic_arm (cfg : RttSpec.Quic.Config.Checked) (before : RttSpec.Quic.State)
    (confirmed : Bool) (cap : Nat) (loss : Option Nat) (candidates : List RttSpec.Quic.TimerCandidate) (idle : Nat)
    (initial : cfg.val.initialRtt < RttSpec.clockLimit) (granularity : cfg.val.granularity < RttSpec.clockLimit)
    (bounded : before.Bounded) (capFits : cap < RttSpec.clockLimit)
    (lossFits : ∀ time, loss = some time → time < RttSpec.clockLimit)
    (lengthFits : candidates.length ≤ 3)
    (times : ∀ c ∈ candidates, c.lastSent < RttSpec.clockLimit) (idleFits : idle < RttSpec.clockLimit) :
    implementation.arm cfg before confirmed cap loss candidates idle =
      RttSpec.Quic.armWithin cfg.val before confirmed cap loss candidates idle := by
  obtain ⟨storage, he, hv⟩ := candidates_encoding candidates lengthFits times
  have valid : (config (encodeConfig cfg.val)).Valid := by
    rw [config_roundtrip cfg.val initial granularity]
    exact cfg.property
  obtain ⟨result, hr, hrv⟩ := TableProofs.ok_of_spec
    (QuicRttTimers.arm_spec (encodeState before) (encodeConfig cfg.val) confirmed (word .U64 cap)
      (loss.map (word .U64)) storage (word .U64 idle) valid)
  have hc : (word .U64 cap).val = cap := by simp only [word_val]; exact Nat.mod_eq_of_lt capFits
  have hi : (word .U64 idle).val = idle := by simp only [word_val]; exact Nat.mod_eq_of_lt idleFits
  have hl : (loss.map (word .U64)).map (·.val) = loss := by
    cases h : loss with
    | none => rfl
    | some time =>
      have ht : (word .U64 time).val = time := by
        simp only [word_val]
        exact Nat.mod_eq_of_lt (lossFits time h)
      simp only [Option.map_some, ht]
  simpa only [implementation, he, hr, fromResult_ok, config_roundtrip cfg.val initial granularity,
    state_roundtrip before bounded, hc, hi, hl, hv] using hrv

theorem quic_check (cfg : RttSpec.Quic.Config)
    (initial : cfg.initialRtt < RttSpec.clockLimit) (granularity : cfg.granularity < RttSpec.clockLimit) :
    implementation.check cfg = (RttSpec.Quic.Config.check cfg).map Subtype.val := by
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec
    (config_new_spec (word .U64 cfg.initialRtt) (word .U64 cfg.granularity))
  have hi : (word .U64 cfg.initialRtt).val = cfg.initialRtt := by
    simp only [word_val]; exact Nat.mod_eq_of_lt initial
  have hg : (word .U64 cfg.granularity).val = cfg.granularity := by
    simp only [word_val]; exact Nat.mod_eq_of_lt granularity
  simp only [implementation, hr, fromResult_ok, hv, hi, hg]
  unfold RttSpec.Quic.Config.check RttSpec.Quic.Config.Valid
  by_cases zero : cfg.granularity = 0
  · simp [zero]; rfl
  · have positive : 0 < cfg.granularity := Nat.pos_of_ne_zero zero
    simp [zero, positive]
    rfl

theorem quic_initial (cfg : RttSpec.Quic.Config.Checked)
    (initial : cfg.val.initialRtt < RttSpec.clockLimit)
    (granularity : cfg.val.granularity < RttSpec.clockLimit) :
    implementation.initial cfg = RttSpec.Quic.initial cfg.val := by
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (initial_spec (encodeConfig cfg.val))
  simpa only [implementation, hr, fromResult_ok, config_roundtrip cfg.val initial granularity] using hv

theorem quic_refresh (before : RttSpec.Quic.State) (newest : Nat)
    (bounded : before.Bounded) (fits : newest < RttSpec.clockLimit) :
    implementation.refreshMinimum before newest = RttSpec.Quic.refreshMinimum before newest := by
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (refresh_spec (encodeState before) (word .U64 newest))
  have value : (word .U64 newest).val = newest := by
    simp only [word_val]; exact Nat.mod_eq_of_lt fits
  simpa only [implementation, hr, fromResult_ok, state_roundtrip before bounded, value] using hv

theorem quic_expire (before : RttSpec.Quic.State) (bounded : before.Bounded) :
    implementation.expire before = RttSpec.Quic.expireWithin before := by
  have nativeBounded : (state (encodeState before)).Bounded := by
    rw [state_roundtrip before bounded]
    exact bounded
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (expire_spec (encodeState before) nativeBounded)
  simpa only [implementation, hr, fromResult_ok, state_roundtrip before bounded] using hv

theorem quic_discard (before : RttSpec.Quic.State) (bounded : before.Bounded) :
    implementation.discardKeys before = RttSpec.Quic.discardKeys before := by
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec (discard_spec (encodeState before))
  simpa only [implementation, hr, fromResult_ok, state_roundtrip before bounded] using hv

theorem quic_pto (cfg : RttSpec.Quic.Config.Checked) (before : RttSpec.Quic.State)
    (numberSpace : RttSpec.Quic.Space) (confirmed : Bool) (cap idle start : Nat)
    (initial : cfg.val.initialRtt < RttSpec.clockLimit)
    (granularity : cfg.val.granularity < RttSpec.clockLimit)
    (bounded : before.Bounded) (capFits : cap < RttSpec.clockLimit)
    (idleFits : idle < RttSpec.clockLimit) (startFits : start < RttSpec.clockLimit) :
    implementation.pto cfg before numberSpace confirmed cap idle start =
      RttSpec.Quic.ptoWithin cfg.val before numberSpace confirmed cap idle start := by
  have valid : (config (encodeConfig cfg.val)).Valid := by
    rw [config_roundtrip cfg.val initial granularity]
    exact cfg.property
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec
    (QuicRttTimers.pto_spec (encodeState before) (encodeConfig cfg.val) (encodeSpace numberSpace)
      confirmed (word .U64 cap) (word .U64 idle) (word .U64 start) valid)
  have hc : (word .U64 cap).val = cap := by simp only [word_val]; exact Nat.mod_eq_of_lt capFits
  have hi : (word .U64 idle).val = idle := by simp only [word_val]; exact Nat.mod_eq_of_lt idleFits
  have hs : (word .U64 start).val = start := by simp only [word_val]; exact Nat.mod_eq_of_lt startFits
  simpa only [implementation, hr, fromResult_ok, config_roundtrip cfg.val initial granularity,
    state_roundtrip before bounded, space_roundtrip, hc, hi, hs] using hv

theorem quic_ack_delay (exponent field : Nat) (exponentFits : exponent < 256)
    (fieldFits : field < RttSpec.clockLimit) :
    implementation.ackDelayMillis exponent field = RttSpec.decodeAckDelay exponent field := by
  obtain ⟨result, hr, hv⟩ := TableProofs.ok_of_spec
    (QuicRttTimers.ack_delay_spec (word .U8 exponent) (word .U64 field))
  have he : (word .U8 exponent).val = exponent := by
    simp only [word_val]; exact Nat.mod_eq_of_lt exponentFits
  have hf : (word .U64 field).val = field := by
    simp only [word_val]; exact Nat.mod_eq_of_lt fieldFits
  simpa only [implementation, hr, fromResult_ok, he, hf] using hv

theorem conforms : RttSpec.Conforms RttAdapter.tcpImplementation implementation where
  tcpCheck := RttAdapter.tcp_check
  tcpInitial := RttAdapter.tcp_initial
  tcpObserve := RttAdapter.tcp_observe
  tcpSelect := RttAdapter.tcp_select
  tcpExpire := RttAdapter.tcp_expire
  tcpBeginData := RttAdapter.tcp_beginData
  tcpClear := RttAdapter.tcp_clear
  tcpRetransmit := RttAdapter.tcp_retransmit
  tcpTimer := RttAdapter.tcp_timer
  quicCheck := quic_check
  quicInitial := quic_initial
  quicReceive := quic_receive
  quicRefresh := quic_refresh
  quicPto := quic_pto
  quicExpire := quic_expire
  quicDiscard := quic_discard
  quicArm := quic_arm
  quicAckDelay := quic_ack_delay

#print axioms quic_pto
#print axioms quic_ack_delay
#print axioms conforms

end QuicRttAdapter
