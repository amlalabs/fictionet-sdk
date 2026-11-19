import TcpEngineRefines.View.Items
import Timers
import RttProofs

/-! # The connection variables as the spec's

`TcbRel t a` says the engine's `control.Tcb` holds the numbers and flags of
the spec's `TcpSpec.Tcb`: one line per field. The fields the engine keeps
elsewhere (the queues, the receive window, the SACK scoreboard, the
timestamp history) are in `Rel` (`TcpEngineRefines/Rel.lean`).

Positions. The sending side's positions are the spec's own (`spos`); the
receiving side's are the spec's plus `2^32` (`rpos`, `control.RECEIVE_BASE`).
Each field is on the side its RFC defines it: SND.WL1 is a peer sequence
number (receiving side), SND.WL2 a peer acknowledgment (sending side),
the last ACK sent and the right edge offered are receiving positions,
SND.UP, the FIN position, the timed segment and the congestion end are
sending positions, and RCV.UP, the held FIN, the SACK trigger and the
SACK history are receiving positions.

Deadlines. `control.later` stops a deadline at `2^63` (`control.FAR`) and
the spec's sums do not: a deadline is stored as `min d 2^63` (`stored`).
The clock stays below `horizon < 2^63`, so a stored deadline is due exactly
when the spec's is (`stored_due`; spec issue E5).

The estimator. `RttRel` holds core's `rtt.Tcp` against the spec's `Rtt`
exactly: the same estimate, and the RTO equal up to core's clock limit
`2^64` (beyond the clock, so never reached as a deadline). The spec raises
the RTO to three seconds when data starts after a lost SYN
(`finishHandshake`, RFC 6298 rule 5.7); the engine does it with core's
`begin_data` on `short_syn_timeout`, which `RttRel` ties to
`synRetransmitted` while the handshake is still open. The three cases the
plan's risk 4 names are proved, each exact on both sides:
`sample_rtt_rel` (one observation is the spec's `sampleRtt`),
`backoff_rel` (core's `expire` is `poll`'s `boundRto` of twice the RTO,
with the lost-SYN flag), and `handshake_rel` (core's `begin_data` is
`finishHandshake`'s three-second floor).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-- A sending-side position: the spec's own. -/
def spos (x : U64) (p : Int) : Prop := (x.val : Int) = p

/-- A receiving-side position: the spec's plus `2^32`. -/
def rpos (x : U64) (p : Int) : Prop := (x.val : Int) = p + 2 ^ 32

/-- `control.FAR`: where stored deadlines stop. -/
def far : Nat := 2 ^ 63

/-- A deadline as stored: `control.later` stops at `2^63`. -/
def stored (r : Option U64) (d : Option TcpSpec.Tick) : Prop :=
  r.map (·.val) = d.map (min · far)

/-- A deadline as the timer table holds it (`TimersProofs.specDeadline`). -/
def storedRow (r : Option Nat) (d : Option TcpSpec.Tick) : Prop := r = d.map (min · far)

/-- The deadline in row `row` of the engine's timer table. -/
def row (t : control.Tcb) (row : Nat) : Option Nat := TimersProofs.specDeadline t.timers row

/-- Spec issue E5: below the horizon a stored deadline is due exactly when
the spec's is. -/
theorem stored_due (now : TcpSpec.Tick) (inside : now < TcpSpec.horizon) (d : Option TcpSpec.Tick) :
    TcpSpec.due now (d.map (min · far)) = TcpSpec.due now d := by
  cases d with
  | none => rfl
  | some x =>
    have big : TcpSpec.horizon < far := by unfold TcpSpec.horizon far; decide
    have iff : min x far ≤ now ↔ x ≤ now := by
      constructor
      · intro h
        rcases Nat.le_total x far with hx | hx
        · rwa [Nat.min_eq_left hx] at h
        · rw [Nat.min_eq_right hx] at h; exact absurd (Nat.lt_of_le_of_lt h inside) (Nat.not_lt.mpr (Nat.le_of_lt big))
      · intro h; exact Nat.le_trans (Nat.min_le_left _ _) h
    simp only [TcpSpec.due, Option.map_some, Option.any_some, iff]

/-- RFC 6298 section 3: the timed segment. -/
def timed (x : control.Timed) : TcpSpec.Timed := ⟨x.start.val, x.stop.val, x.sent_at.val⟩

/-- RFC 6298: core's estimator holds the spec's `Rtt`. `synRetransmitted`
and `st` are the spec TCB's, for the lost-SYN rule. -/
structure RttRel (r : rtt.Tcp) (cfg : rtt.TcpConfig) (ceiling : Option U64) (a : TcpSpec.Rtt)
    (synRetransmitted : Bool) (st : TcpSpec.State) : Prop where
  valid : (RttProofs.config cfg).Valid
  bounded : (RttProofs.tcp r).Bounded
  estimate : r.estimate.map RttProofs.estimate = a.estimate
  rto : r.rto.val = min RttSpec.clockLimit a.rto
  /-- RFC 6298 section 2.4: `Rtt.settings`'s granularity. -/
  granularity : cfg.granularity.val = max 1 a.granularity
  /-- RFC 6298 section 2.4: the one-second floor. -/
  minimum : cfg.minimum.val = 1000
  /-- RFC 6298 section 2.5: `Rtt.settings`'s ceiling. -/
  maximum : cfg.maximum.map (·.val) = a.ceiling.map (max 60000)
  ceiling : ceiling.map (·.val) = a.ceiling
  /-- RFC 6298 rule 5.7: the engine's lost-SYN flag implies the spec's. -/
  shortSyn : r.short_syn_timeout = true → synRetransmitted = true
  /-- While the handshake is open, a lost SYN is in the engine's flag. -/
  synPending : synRetransmitted = true → (st = .synSent ∨ st = .synReceived) →
    r.short_syn_timeout = true

/-- The timeout `Rtt.settings` computes depends only on the granularity,
the floor and the ceiling. -/
theorem timeout_settings (cfg : RttSpec.Tcp.Config.Checked) (a : TcpSpec.Rtt)
    (g : cfg.val.granularity = max 1 a.granularity) (m : cfg.val.minimum = 1000)
    (c : cfg.val.maximum = a.ceiling.map (max 60000)) (e : RttSpec.Precision.Estimate) :
    RttSpec.Precision.timeout cfg e = RttSpec.Precision.timeout a.settings e := by
  simp only [RttSpec.Precision.timeout, TcpSpec.Rtt.settings, g, m, c]

/-- RFC 6298 section 2.3: one RTT sample keeps `RttRel`, with the spec's
`sampleRtt`. The engine's `sample_rtt` observes `(0, sample)`, not
retransmitted. -/
theorem sample_rtt_rel {r : rtt.Tcp} {cfg : rtt.TcpConfig} {ceiling : Option U64}
    {a : TcpSpec.Rtt} {syn : Bool} {st : TcpSpec.State}
    (rel : RttRel r cfg ceiling a syn st) (sample : U64) :
    ∃ r', rtt.Tcp.observe cfg r ⟨0#u64, sample, false, false⟩ = ok r' ∧
      RttRel r' cfg ceiling (TcpSpec.sampleRtt a sample.val) syn st := by
  obtain ⟨r', hr, hv⟩ := TableProofs.ok_of_spec
    (RttProofs.tcp_observe_spec cfg r ⟨0#u64, sample, false, false⟩ rel.valid rel.bounded)
  have fits : sample.val < RttSpec.clockLimit := by
    have := sample.hBounds; simp only [RttSpec.clockLimit]; scalar_tac
  have hobs : RttSpec.FiniteTcp.observe ⟨RttProofs.config cfg, rel.valid⟩ (RttProofs.tcp r)
      (RttProofs.sample ⟨0#u64, sample, false, false⟩) =
      RttSpec.FiniteTcp.measure ⟨RttProofs.config cfg, rel.valid⟩ (RttProofs.tcp r) sample.val := by
    simp [RttSpec.FiniteTcp.observe, RttProofs.sample, RttSpec.Tcp.Sample.Eligible]
  rw [hobs] at hv
  have bounded' : (RttProofs.tcp r').Bounded := by
    rw [hv]
    exact RttSpec.FiniteTcp.measure_bounded _ _ _ rel.bounded fits
  have hest : r'.estimate.map RttProofs.estimate =
      some (RttSpec.Precision.update (r.estimate.map RttProofs.estimate) sample.val) :=
    congrArg RttSpec.FiniteTcp.State.estimate hv
  have hrto : r'.rto.val = min RttSpec.clockLimit (RttSpec.Precision.timeout
      ⟨RttProofs.config cfg, rel.valid⟩
      (RttSpec.Precision.update (r.estimate.map RttProofs.estimate) sample.val)) :=
    congrArg RttSpec.FiniteTcp.State.rto hv
  have hshort : r'.short_syn_timeout = r.short_syn_timeout :=
    congrArg RttSpec.FiniteTcp.State.shortSynTimeout hv
  have settings := timeout_settings ⟨RttProofs.config cfg, rel.valid⟩ a
    (by simpa [RttProofs.config] using rel.granularity) (by simpa [RttProofs.config] using rel.minimum)
    (by simpa [RttProofs.config] using rel.maximum)
  refine ⟨r', hr, ⟨rel.valid, bounded', ?_, ?_, rel.granularity, rel.minimum, rel.maximum,
    rel.ceiling, ?_, ?_⟩⟩
  · rw [hest, rel.estimate]; rfl
  · rw [hrto, settings, rel.estimate]; rfl
  · rw [hshort]; exact rel.shortSyn
  · rw [hshort]; exact rel.synPending


/-- RFC 6298 section 5.5: a retransmission timeout keeps `RttRel`, with the
spec's back-off (`poll`: `boundRto` of twice the RTO, and
`synRetransmitted` set when the head is a SYN). The engine's `timeout`
calls `expire` with the head's SYN flag. -/
theorem backoff_rel {r : rtt.Tcp} {cfg : rtt.TcpConfig} {ceiling : Option U64}
    {a : TcpSpec.Rtt} {syn : Bool} {st : TcpSpec.State}
    (rel : RttRel r cfg ceiling a syn st) (headSyn : Bool) :
    ∃ r', rtt.Tcp.expire cfg r headSyn = ok r' ∧
      RttRel r' cfg ceiling { a with rto := TcpSpec.boundRto a (2 * a.rto) } (syn || headSyn) st := by
  obtain ⟨r', hr, hv⟩ := TableProofs.ok_of_spec
    (RttProofs.tcp_expire_spec cfg r headSyn rel.valid rel.bounded)
  have bounded' : (RttProofs.tcp r').Bounded := by
    rw [hv]; exact RttSpec.FiniteTcp.expire_bounded _ _ _ rel.bounded
  rw [RttFacts.expire_eq] at hv
  have hest : r'.estimate.map RttProofs.estimate = r.estimate.map RttProofs.estimate :=
    congrArg RttSpec.FiniteTcp.State.estimate hv
  have hrto := congrArg RttSpec.FiniteTcp.State.rto hv
  have hshort : r'.short_syn_timeout = (r.short_syn_timeout || headSyn) :=
    congrArg RttSpec.FiniteTcp.State.shortSynTimeout hv
  simp only [RttProofs.tcp, RttProofs.config] at hrto
  refine ⟨r', hr, ⟨rel.valid, bounded', ?_, ?_, rel.granularity, rel.minimum, rel.maximum,
    rel.ceiling, ?_, ?_⟩⟩
  · rw [hest, rel.estimate]
  · rw [hrto]
    have hr := rel.rto
    have hmin := rel.minimum
    have hmax := rel.maximum
    simp only [TcpSpec.boundRto, RttSpec.clockLimit] at hr ⊢
    cases hm : cfg.maximum <;> cases hc : a.ceiling <;>
      simp only [hm, hc, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at hmax ⊢
    · rw [hr, hmin]; omega
    · rw [hr, hmin, hmax]; omega
  · rw [hshort]
    intro h
    cases headSyn with
    | true => simp
    | false => simp only [Bool.or_false] at h ⊢; exact rel.shortSyn h
  · rw [hshort]
    intro h hst
    cases headSyn with
    | true => simp
    | false => simp only [Bool.or_false] at h ⊢; exact rel.synPending h hst

/-- RFC 6298 rule 5.7: the end of the handshake keeps `RttRel` with the
spec's `finishHandshake`. After a lost SYN the engine's `finish_handshake`
calls `begin_data`, which raises the RTO to three seconds as the spec does;
otherwise it leaves the estimator alone. `st'` is the state after the
handshake. -/
theorem handshake_rel {r : rtt.Tcp} {cfg : rtt.TcpConfig} {ceiling : Option U64}
    {a : TcpSpec.Rtt} {syn : Bool} {st st' : TcpSpec.State}
    (rel : RttRel r cfg ceiling a syn st) (opening : st = .synSent ∨ st = .synReceived)
    (opened : ¬ (st' = .synSent ∨ st' = .synReceived)) :
    if syn then ∃ r', rtt.Tcp.begin_data r = ok r' ∧
        RttRel r' cfg ceiling { a with rto := max 3000 a.rto } syn st'
      else RttRel r cfg ceiling a syn st' := by
  cases syn with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨rel.valid, rel.bounded, rel.estimate, rel.rto, rel.granularity, rel.minimum,
      rel.maximum, rel.ceiling, rel.shortSyn, fun h => absurd h (by simp)⟩
  | true =>
    simp only [↓reduceIte]
    have short : r.short_syn_timeout = true := rel.synPending rfl opening
    obtain ⟨r', hr, hv⟩ := TableProofs.ok_of_spec (RttProofs.tcp_begin_data_spec r)
    have bounded' : (RttProofs.tcp r').Bounded := by
      rw [hv]; exact RttSpec.FiniteTcp.beginData_bounded _ rel.bounded
    have hest : r'.estimate.map RttProofs.estimate = r.estimate.map RttProofs.estimate :=
      congrArg RttSpec.FiniteTcp.State.estimate hv
    have hrto := congrArg RttSpec.FiniteTcp.State.rto hv
    have hshort : r'.short_syn_timeout = false :=
      congrArg RttSpec.FiniteTcp.State.shortSynTimeout hv
    simp only [RttProofs.tcp, RttSpec.FiniteTcp.beginData, short, ↓reduceIte] at hrto
    refine ⟨r', hr, ⟨rel.valid, bounded', ?_, ?_, rel.granularity, rel.minimum, rel.maximum,
      rel.ceiling, ?_, ?_⟩⟩
    · rw [hest, rel.estimate]
    · rw [hrto, rel.rto]
      simp only [RttSpec.clockLimit]
      omega
    · intro _; rfl
    · intro _ h; exact absurd h opened

/-- Every number and flag of `control.Tcb`, one line per field, against the
spec's `Tcb`. -/
structure TcbRel (t : control.Tcb) (a : TcpSpec.Tcb) : Prop where
  sndUna : spos t.snd_una a.sndUna
  sndNext : spos t.snd_next a.sndNext
  rcvNext : rpos t.rcv_next a.rcvNext
  now : t.now.val = a.now
  sndWindow : t.snd_window.val = a.sndWindow
  rcvWindow : t.rcv_window.val = a.rcvWindow
  maxRcvRight : rpos t.max_rcv_right a.maxRcvRight
  lastAckSent : rpos t.last_ack_sent a.lastAckSent
  sndWl1 : rpos t.snd_wl1 a.sndWl1
  sndWl2 : spos t.snd_wl2 a.sndWl2
  congestion : cong t.congestion = a.congestion
  state : state t.state = a.state
  passive : t.passive = a.passive
  scaling : t.scaling = a.scaling
  timestampsActive : t.timestamps_active = a.timestampsActive
  sackPeer : t.sack_peer = a.sackPeer
  ecnActive : t.ecn_active = a.ecnActive
  batchPending : t.batch_pending = a.batchPending
  peerFin : t.peer_fin = a.peerFin
  endSent : t.end_sent = a.endSent
  closeQueued : t.close_queued = a.closeQueued
  synRetransmitted : t.syn_retransmitted = a.synRetransmitted
  sendScale : t.send_scale.val = a.sendScale
  receiveScale : t.receive_scale.val = a.receiveScale
  iss : spos t.iss a.iss
  maxWindow : t.max_window.val = a.maxWindow
  peerMss : t.peer_mss.map (·.val) = a.peerMss
  sndUp : ∀ p, a.sndUp = some p ↔ ∃ x, t.snd_up = some x ∧ spos x p
  rcvUp : ∀ p, a.rcvUp = some p ↔ ∃ x, t.rcv_up = some x ∧ rpos x p
  heldFin : ∀ p, a.heldFin = some p ↔ ∃ x, t.held_fin = some x ∧ rpos x p
  finSeq : ∀ p, a.finSeq = some p ↔ ∃ x, t.fin_seq = some x ∧ spos x p
  delivered : t.delivered.val = a.delivered
  lastSentAt : t.last_sent_at.val = a.lastSentAt
  userDeadline : stored t.user_deadline a.userDeadline
  /-- The timer table is well formed (core's invariant). -/
  table : TimersProofs.Inv t.timers
  pending : storedRow (row t control.PENDING.val) a.pendingUntil
  application : storedRow (row t control.APPLICATION.val) a.applicationDeadline
  timeWait : storedRow (row t control.TIME_WAIT.val) a.timeWaitUntil
  retransmit : storedRow (row t control.RETRANSMIT.val) a.retransmitAt
  ackDue : storedRow (row t control.ACK_DUE.val) a.ackDue
  probe : storedRow (row t control.PROBE.val) a.probeAt
  override : storedRow (row t control.OVERRIDE.val) a.overrideAt
  keep : storedRow (row t control.KEEP.val) a.keepAt
  /-- RFC 9293 section 3.8.6.1: the probe interval, under the clip `Tcb::rto`
  applies when `finalize` copies the RTO into it (audit D8), the form
  `RttRel.rto` has. Below the `Spent` margin (`horizon / 2`) it is exact. -/
  probeInterval : t.probe_interval.val = min a.probeInterval far
  unackedBytes : t.unacked_bytes.val = a.unackedBytes
  unackedSegments : t.unacked_segments.val = a.unackedSegments
  timing : t.timing.map timed = a.timing
  challengeStart : t.challenge_start.val = a.challengeStart
  challengeCount : t.challenge_count.val = a.challengeCount
  rtt : RttRel t.rtt t.rtt_config t.ceiling a.rtt a.synRetransmitted a.state
  /-- The estimator restarts at the configured initial RTO (`startSyn`). -/
  rttInitial : t.rtt_config.initial_rto.val = a.initialRto
  tsRecent : t.ts_recent.map (fun x => (seq x.1, x.2.val)) = a.tsRecent
  lastPeerTimestamp : t.last_peer_timestamp.map seq = a.lastPeerTimestamp
  tsLastSent : seq t.ts_last_sent = a.tsLastSent
  /-- The timestamp clock start, signed (`lift_signed` of SND.NXT; Astra
  19:07 must-fix 1). It is within half a cycle of a position below `2^64`. -/
  tsClockStart : t.ts_clock_start.val = a.tsClockStart
  tsClockRange : -(2 ^ 31 : Int) ≤ t.ts_clock_start.val ∧ t.ts_clock_start.val < 2 ^ 64 + 2 ^ 31
  echoCe : t.echo_ce = a.echoCe
  cwrPending : t.cwr_pending = a.cwrPending
  congestionEnd : spos t.congestion_end a.congestionEnd
  ecnBlocked : stored t.ecn_blocked_until a.ecnBlockedUntil
  sackTrigger : ∀ p, a.sackTrigger = some p ↔ ∃ x, t.sack_trigger = some x ∧ rpos x p
  sackHistoryLen : t.sack_history_len.val ≤ 4
  sackHistory : List.Forall₂ (fun x p => rpos x.1 p.1 ∧ rpos x.2 p.2)
    (t.sack_history.val.take t.sack_history_len.val) a.sackHistory
  keepProbes : t.keep_probes.val = a.keepProbes
  lastReceived : t.last_received.val = a.lastReceived
  quietUntil : stored t.quiet_until a.quietUntil
  sourceRoute : t.source_route.map route = a.sourceRoute
  nagle : t.nagle = a.nagle
  holdWindow : t.hold_window = a.holdWindow
  keepAlive : t.keep_alive = a.keepAlive
  reportErrors : t.report_errors = a.reportErrors
  reportDelivery : t.report_delivery = a.reportDelivery
  routeFromUser : t.route_from_user = a.routeFromUser
  byteCounting : t.byte_counting = a.byteCounting
  ipv6 : t.ipv6 = a.ipv6
  scaleEnabled : t.scale_enabled = a.scaleEnabled
  timestampsEnabled : t.timestamps_enabled = a.timestampsEnabled
  ecnEnabled : t.ecn_enabled = a.ecnEnabled
  sackEnabled : t.sack_enabled = a.sackEnabled
  ackMitigation : t.ack_mitigation = a.ackMitigation
  diffserv : t.diffserv.val = a.diffserv.toNat
  ttl : t.ttl.val = a.ttl.toNat
  offeredScale : t.offered_scale.val = a.offeredScale
  overrideTimeout : t.override_timeout.val = a.overrideTimeout
  r1 : t.r1.val = a.r1
  r2 : t.r2.map (·.val) = a.r2
  r2Syn : t.r2_syn.val = a.r2Syn
  challengeLimit : t.challenge_limit.val = a.challengeLimit
  challengeInterval : t.challenge_interval.val = a.challengeInterval
  sendCapacity : t.send_capacity.val = a.sendCapacity
  receiveCapacity : t.receive_capacity.val = a.receiveCapacity
  deliveryLimit : t.delivery_limit.val = a.deliveryLimit.toNat
  localMss : t.local_mss.val = a.localMss
  mmsR : t.mms_r.val = a.mmsR
  sendFraction : 0 < t.send_fraction.2.val ∧
    (t.send_fraction.1.val : Rat) / t.send_fraction.2.val = a.sendFraction
  receiveFraction : 0 < t.receive_fraction.2.val ∧
    (t.receive_fraction.1.val : Rat) / t.receive_fraction.2.val = a.receiveFraction
  timerSlack : t.timer_slack.val = a.timerSlack
  initialRto : t.initial_rto.val = a.initialRto
  pathMtu : t.path_mtu.val = a.pathMtu
  tsOffset : seq t.ts_offset = a.tsOffset
  keepIdle : t.keep_idle.val = a.keepIdle
  keepInterval : t.keep_interval.val = a.keepInterval
  keepLimit : t.keep_limit.val = a.keepLimit

#print axioms stored_due
#print axioms sample_rtt_rel
#print axioms backoff_rel
#print axioms handshake_rel

end TcpEngineRefines
