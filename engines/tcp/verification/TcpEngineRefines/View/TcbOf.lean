import TcpEngineRefines.View.Tcb

/-! # The spec TCB an engine TCB stands for

`tcbOf base t` reads every field `TcbRel` relates off the engine's
`control.Tcb` `t`, the way `TcbRel` relates it (sending positions as they
are, receiving positions less `2^32`, deadlines as stored, the timer rows
through `TimersProofs.specDeadline`, the estimator through `RttProofs`),
and takes every other field (the queues, the receive window's text, the
timestamp history, the SACK ranges, the deferred segments) from `base`.

`tcbRel_tcbOf`: `TcbRel t (tcbOf base t)` holds whenever `t` keeps the
engine's own invariants: deadlines stored at most `2^63` (`control.later`),
a well-formed timer table, the estimator related (`RttRel`), the estimator
restarting at the configured initial RTO, at most four remembered SACK
blocks, and positive fraction denominators. No field is left out: each
line of `TcbRel` is proved, so a relation built this way is the whole
relation.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-- A receiving-side position as the spec's. -/
def rposOf (x : U64) : Int := (x.val : Int) - 2 ^ 32

/-- The estimator `t` holds, as the spec's `Rtt`. -/
def rttOf (t : control.Tcb) : TcpSpec.Rtt :=
  { estimate := t.rtt.estimate.map RttProofs.estimate, rto := t.rtt.rto.val,
    granularity := t.rtt_config.granularity.val, ceiling := t.ceiling.map (·.val) }

/-- The spec TCB the engine TCB `t` holds; the fields `TcbRel` does not
relate come from `base`. -/
def tcbOf (base : TcpSpec.Tcb) (t : control.Tcb) : TcpSpec.Tcb :=
  { base with
    sndUna := t.snd_una.val, sndNext := t.snd_next.val, rcvNext := rposOf t.rcv_next,
    now := t.now.val, sndWindow := t.snd_window.val, rcvWindow := t.rcv_window.val,
    maxRcvRight := rposOf t.max_rcv_right, lastAckSent := rposOf t.last_ack_sent,
    sndWl1 := rposOf t.snd_wl1, sndWl2 := t.snd_wl2.val, congestion := cong t.congestion,
    state := state t.state, passive := t.passive, scaling := t.scaling,
    timestampsActive := t.timestamps_active, sackPeer := t.sack_peer,
    sackReported := t.sack_reported, ecnActive := t.ecn_active,
    batchPending := t.batch_pending, peerFin := t.peer_fin, endSent := t.end_sent,
    closeQueued := t.close_queued, synRetransmitted := t.syn_retransmitted,
    sendScale := t.send_scale.val, receiveScale := t.receive_scale.val, iss := t.iss.val,
    maxWindow := t.max_window.val, peerMss := t.peer_mss.map (·.val),
    sndUp := t.snd_up.map (fun x => (x.val : Int)), rcvUp := t.rcv_up.map rposOf,
    heldFin := t.held_fin.map rposOf, finSeq := t.fin_seq.map (fun x => (x.val : Int)),
    delivered := t.delivered.val, lastSentAt := t.last_sent_at.val,
    userDeadline := t.user_deadline.map (·.val),
    pendingUntil := row t control.PENDING.val,
    applicationDeadline := row t control.APPLICATION.val,
    timeWaitUntil := row t control.TIME_WAIT.val, retransmitAt := row t control.RETRANSMIT.val,
    ackDue := row t control.ACK_DUE.val, probeAt := row t control.PROBE.val,
    overrideAt := row t control.OVERRIDE.val, keepAt := row t control.KEEP.val,
    probeInterval := t.probe_interval.val, unackedBytes := t.unacked_bytes.val,
    unackedSegments := t.unacked_segments.val, timing := t.timing.map timed,
    challengeStart := t.challenge_start.val, challengeCount := t.challenge_count.val,
    rtt := rttOf t, tsRecent := t.ts_recent.map (fun x => (seq x.1, x.2.val)),
    lastPeerTimestamp := t.last_peer_timestamp.map seq, tsLastSent := seq t.ts_last_sent,
    tsClockStart := t.ts_clock_start.val, echoCe := t.echo_ce, cwrPending := t.cwr_pending,
    congestionEnd := t.congestion_end.val,
    ecnBlockedUntil := t.ecn_blocked_until.map (·.val), sackTrigger := t.sack_trigger.map rposOf,
    sackHistory := (t.sack_history.val.take t.sack_history_len.val).map
      (fun x => (rposOf x.1, rposOf x.2)),
    keepProbes := t.keep_probes.val, lastReceived := t.last_received.val,
    quietUntil := t.quiet_until.map (·.val), sourceRoute := t.source_route.map route,
    nagle := t.nagle, holdWindow := t.hold_window, keepAlive := t.keep_alive,
    reportErrors := t.report_errors, reportDelivery := t.report_delivery,
    routeFromUser := t.route_from_user, byteCounting := t.byte_counting, ipv6 := t.ipv6,
    scaleEnabled := t.scale_enabled, timestampsEnabled := t.timestamps_enabled,
    ecnEnabled := t.ecn_enabled, sackEnabled := t.sack_enabled,
    ackMitigation := t.ack_mitigation, diffserv := UInt8.ofNat t.diffserv.val,
    ttl := UInt8.ofNat t.ttl.val, offeredScale := t.offered_scale.val,
    overrideTimeout := t.override_timeout.val, r1 := t.r1.val, r2 := t.r2.map (·.val),
    r2Syn := t.r2_syn.val, challengeLimit := t.challenge_limit.val,
    challengeInterval := t.challenge_interval.val, sendCapacity := t.send_capacity.val,
    receiveCapacity := t.receive_capacity.val,
    deliveryLimit := UInt64.ofNat t.delivery_limit.val, localMss := t.local_mss.val,
    mmsR := t.mms_r.val,
    sendFraction := (t.send_fraction.1.val : Rat) / t.send_fraction.2.val,
    receiveFraction := (t.receive_fraction.1.val : Rat) / t.receive_fraction.2.val,
    timerSlack := t.timer_slack.val, initialRto := t.initial_rto.val, pathMtu := t.path_mtu.val,
    tsOffset := seq t.ts_offset, keepIdle := t.keep_idle.val,
    keepInterval := t.keep_interval.val, keepLimit := t.keep_limit.val }

/-- A deadline the engine stored at most `2^63` is stored as itself. -/
theorem stored_self {r : Option U64} (le : ∀ x, r = some x → x.val ≤ far) :
    stored r (r.map (·.val)) := by
  cases r with
  | none => rfl
  | some x =>
    simp only [stored, Option.map_some, Option.some.injEq]
    exact (Nat.min_eq_left (le x rfl)).symm

theorem storedRow_self {r : Option Nat} (le : ∀ x, r = some x → x ≤ far) : storedRow r r := by
  cases r with
  | none => rfl
  | some x =>
    simp only [storedRow, Option.map_some, Option.some.injEq]
    exact (Nat.min_eq_left (le x rfl)).symm

theorem spos_iff (o : Option U64) :
    ∀ p, o.map (fun x => (x.val : Int)) = some p ↔ ∃ x, o = some x ∧ spos x p := by
  intro p
  cases o <;> simp [spos, eq_comm]

theorem rpos_iff (o : Option U64) :
    ∀ p, o.map rposOf = some p ↔ ∃ x, o = some x ∧ rpos x p := by
  intro p
  cases o with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.some.injEq, rpos, rposOf, exists_eq_left']
    omega

/-- What `tcbOf` needs of the engine TCB: its own invariants. -/
structure TcbOk (t : control.Tcb) : Prop where
  userDeadline : ∀ x, t.user_deadline = some x → x.val ≤ far
  ecnBlocked : ∀ x, t.ecn_blocked_until = some x → x.val ≤ far
  quietUntil : ∀ x, t.quiet_until = some x → x.val ≤ far
  rows : ∀ r x, row t r = some x → x ≤ far
  probeInterval : t.probe_interval.val ≤ far
  table : TimersProofs.Inv t.timers
  rtt : RttRel t.rtt t.rtt_config t.ceiling (rttOf t) t.syn_retransmitted (state t.state)
  rttInitial : t.rtt_config.initial_rto.val = t.initial_rto.val
  sackHistoryLen : t.sack_history_len.val ≤ 4
  tsClockRange : -(2 ^ 31 : Int) ≤ t.ts_clock_start.val ∧ t.ts_clock_start.val < 2 ^ 64 + 2 ^ 31
  sendFraction : 0 < t.send_fraction.2.val
  receiveFraction : 0 < t.receive_fraction.2.val

/-- Every line of `TcbRel` holds between an engine TCB that keeps its own
invariants and the spec TCB it stands for. -/
theorem tcbRel_tcbOf (base : TcpSpec.Tcb) {t : control.Tcb} (ok : TcbOk t) :
    TcbRel t (tcbOf base t) where
  sndUna := rfl
  sndNext := rfl
  rcvNext := by simp [rpos, tcbOf, rposOf]
  now := rfl
  sndWindow := rfl
  rcvWindow := rfl
  maxRcvRight := by simp [rpos, tcbOf, rposOf]
  lastAckSent := by simp [rpos, tcbOf, rposOf]
  sndWl1 := by simp [rpos, tcbOf, rposOf]
  sndWl2 := rfl
  congestion := rfl
  state := rfl
  passive := rfl
  scaling := rfl
  timestampsActive := rfl
  sackPeer := rfl
  sackReported := rfl
  ecnActive := rfl
  batchPending := rfl
  peerFin := rfl
  endSent := rfl
  closeQueued := rfl
  synRetransmitted := rfl
  sendScale := rfl
  receiveScale := rfl
  iss := rfl
  maxWindow := rfl
  peerMss := rfl
  sndUp := spos_iff t.snd_up
  rcvUp := rpos_iff t.rcv_up
  heldFin := rpos_iff t.held_fin
  finSeq := spos_iff t.fin_seq
  delivered := rfl
  lastSentAt := rfl
  userDeadline := stored_self ok.userDeadline
  table := ok.table
  pending := storedRow_self (ok.rows _)
  application := storedRow_self (ok.rows _)
  timeWait := storedRow_self (ok.rows _)
  retransmit := storedRow_self (ok.rows _)
  ackDue := storedRow_self (ok.rows _)
  probe := storedRow_self (ok.rows _)
  override := storedRow_self (ok.rows _)
  keep := storedRow_self (ok.rows _)
  probeInterval := (Nat.min_eq_left ok.probeInterval).symm
  unackedBytes := rfl
  unackedSegments := rfl
  timing := rfl
  challengeStart := rfl
  challengeCount := rfl
  rtt := ok.rtt
  rttInitial := ok.rttInitial
  tsRecent := rfl
  lastPeerTimestamp := rfl
  tsLastSent := rfl
  tsClockStart := rfl
  tsClockRange := ok.tsClockRange
  echoCe := rfl
  cwrPending := rfl
  congestionEnd := rfl
  ecnBlocked := stored_self ok.ecnBlocked
  sackTrigger := rpos_iff t.sack_trigger
  sackHistoryLen := ok.sackHistoryLen
  sackHistory := by
    show List.Forall₂ _ _ ((t.sack_history.val.take t.sack_history_len.val).map _)
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr (fun x _ => ⟨?_, ?_⟩) <;> simp [rpos, rposOf]
  keepProbes := rfl
  lastReceived := rfl
  quietUntil := stored_self ok.quietUntil
  sourceRoute := rfl
  nagle := rfl
  holdWindow := rfl
  keepAlive := rfl
  reportErrors := rfl
  reportDelivery := rfl
  routeFromUser := rfl
  byteCounting := rfl
  ipv6 := rfl
  scaleEnabled := rfl
  timestampsEnabled := rfl
  ecnEnabled := rfl
  sackEnabled := rfl
  ackMitigation := rfl
  diffserv := by
    show _ = (UInt8.ofNat t.diffserv.val).toNat
    rw [UInt8.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
  ttl := by
    show _ = (UInt8.ofNat t.ttl.val).toNat
    rw [UInt8.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
  offeredScale := rfl
  overrideTimeout := rfl
  r1 := rfl
  r2 := rfl
  r2Syn := rfl
  challengeLimit := rfl
  challengeInterval := rfl
  sendCapacity := rfl
  receiveCapacity := rfl
  deliveryLimit := by
    show _ = (UInt64.ofNat t.delivery_limit.val).toNat
    rw [UInt64.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
  localMss := rfl
  mmsR := rfl
  sendFraction := ⟨ok.sendFraction, rfl⟩
  receiveFraction := ⟨ok.receiveFraction, rfl⟩
  timerSlack := rfl
  initialRto := rfl
  pathMtu := rfl
  tsOffset := rfl
  keepIdle := rfl
  keepInterval := rfl
  keepLimit := rfl

#print axioms tcbRel_tcbOf

end TcpEngineRefines
