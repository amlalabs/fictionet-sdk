import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.WaitsAgree
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRto (rtoExpiryCount)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoOk

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Phase 4 (`TcpLayerTopTimersTickRtoOk`): the connection log with an RTO backoff

The record's last connection log `inc` grows by `rtoEntries inc r c' now` (an RTO
backoff of the row `r`, `TcpLayerTopTimersTickRtoCond`). This module shows the grown log
is correct for its pair and owes nothing:

* `flightSize_of_row`: the RFC's FlightSize is SND.MAX - SND.UNA of the row;
* `rto_cong_cond`: the congestion entry after the expiry meets the congestion rules
  (RFC 5681 §3.1 equation 4, RFC 9438 §4.6), given `ResentByTimerSync`;
* `rto_cwnd_valid`: the CWR reduction after the expiry keeps the protocol log valid;
* `rto_backoff_ok`: `Inc.Ok` and `NoPendingEndpointObligations` of the grown log, from
  `TcpLayerTopTimersRtoRfc.rto_backoff_burst_rfc`.

The resend premise relates the outstanding position in the connection log
to the row's recorded timer retransmissions.
-/

/-- The log and row agree whether the earliest outstanding position has
already been resent by a retransmission timer. -/
def ResentByTimerSync {Bf Rn : Type} (r : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  established inc.agreed inc.proto = true →
    resentByTimer inc.agreed (entries inc.log) =
      TcpLayerRetransmitTimeout.unaResent r

/-- The lifted outstanding interval agrees with the retransmission log at
every position that can become SND.UNA on a later acknowledgment. -/
def TimerResentRange {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  ∀ pos, row.send.una.val ≤ pos → pos < row.send.max.val →
    (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat pos)).2 =
      decide (InRun row.send_cold.timer_resent pos)

/-- The selected record's retry history an ordinary backoff of the row `r` at
`now` reads: the counted expiry of the stall, its Option-valued stall clock
(`seq.FAR` maps to `none`), a deferred SYN origin only while the SYN is
outstanding, every earlier deferred origin a SYN while the SYN is outstanding,
and the row's SMSS within the path's cap (RFC 5681 §2). -/
def BackoffRetry {Bf Rn : Type} (lcfg : LocalConfig) (inc : Inc Msg) (r : conn.Conn Bf Rn)
    (now : U64) : Prop :=
  (rtoExpiryCount r).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat r.send.una.val)) U8.max ∧
    rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val) =
      (if rtoSince r = seq.FAR then none else some (rtoSince r).val) ∧
    ((deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn) = true →
      r.send.una = r.send.iss) ∧
    (r.send.una = r.send.iss → ∀ pre, pre <+: entries inc.log →
      earliestOutstanding inc.agreed (proj pre) = none →
      ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true) ∧
    (established inc.agreed inc.proto = true → ∀ net, network inc.pair = some net →
      r.congestion.mss.val ≤ smssCap lcfg net inc.agreed (entries inc.log)) ∧
    TcpLayerTopTimersTickRow.WaitsAgree r inc

/-- A timeout changes neither the range nor the evidence for any emitted resend. -/
theorem timer_resent_range_backoff {Bf Rn : Type} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (range : TimerResentRange r inc)
    (una : row.send.una = r.send.una) (maxSent : row.send.max = r.send.max)
    (endResent : row.send_cold.timer_resent = r.send_cold.timer_resent)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    TimerResentRange row (TcpLayerTopFrame.Inc.appendOwn inc
      ((rtoBackoffEntries t cong cr na rep : List (Entry Msg)).map Ev.entry)) := by
  intro pos start finish
  rw [una] at start
  rw [maxSent] at finish
  simp only [TcpLayerTopFrame.appendOwn_agreed, TcpLayerTopFrame.appendOwn_entries,
    TcpLayerTopTimersTickRtoRmiLog.entries_map_entry,
    TcpLayerTopTimersTickRtoRmiLog.timerResentPosition_backoff, endResent]
  exact range pos start finish

/-- A backoff retains the earlier resend evidence when it keeps SND.UNA and
the emitted frontier. The expiry itself records no transmission. -/
theorem resentByTimerSync_backoff {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (synced : ResentByTimerSync row inc)
    (una : row'.send.una = row.send.una)
    (frontier : row'.send_cold.timer_resent = row.send_cold.timer_resent)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    ResentByTimerSync row' (TcpLayerTopFrame.Inc.appendOwn inc
      ((TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep).map Ev.entry)) := by
  intro establishedAfter
  have establishedBefore : established inc.agreed inc.proto = true := by
    change established inc.agreed
      (proj (entries (TcpLayerTopFrame.Inc.appendOwn inc _).log)) = true at establishedAfter
    change established inc.agreed (proj (entries inc.log)) = true
    simpa only [TcpLayerTopFrame.appendOwn_entries,
      TcpLayerTopTimersTickRtoRmiLog.entries_map_entry, TcpLayerTopTimersTickRtoRmiQuiet.proj_backoff,
      TcpLayerTopTimersTickRtoRmiQuiet.established_cw] using establishedAfter
  change resentByTimer inc.agreed (entries (TcpLayerTopFrame.Inc.appendOwn inc _).log) = _
  rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry,
    TcpLayerTopTimersTickRtoRmiLog.resentByTimer_backoff, synced establishedBefore]
  unfold TcpLayerRetransmitTimeout.unaResent
  rw [show row'.incarnation.send.una = row.incarnation.send.una from una,
    show row'.incarnation.send_cold.timer_resent = row.incarnation.send_cold.timer_resent from frontier]

open TcpLayerTopFrame
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet

/-- One step of the RFC 6298 fold keeps the RTO between 0 and the 60 s cap. -/
theorem rtoStep_range {M : Type} (a : Agreed) (st : RtoState) (pe : List (Entry M) × Entry M)
    (h : 0 ≤ st.rto ∧ st.rto ≤ 60000) :
    0 ≤ (rtoStep tcpEndpointConfig.rto a st pe).rto ∧
      (rtoStep tcpEndpointConfig.rto a st pe).rto ≤ 60000 := by
  have hcap : tcpEndpointConfig.rto.cap = some 60000 := rfl
  have hb : ∀ d, 0 ≤ tcpEndpointConfig.rto.bound d ∧ tcpEndpointConfig.rto.bound d ≤ 60000 := by
    intro d
    unfold RtoProfile.bound
    rw [hcap]
    refine ⟨le_min (by norm_num) ?_, min_le_left _ _⟩
    exact le_trans (show (0 : Rat) ≤ 1000 by norm_num) (le_max_left _ _)
  have hst1 : ∀ st1 : RtoState, 0 ≤ st1.rto ∧ st1.rto ≤ 60000 → ∀ b : Bool,
      0 ≤ (if b = true then { st1 with rto := 3000, shortSyn := false } else st1).rto ∧
        (if b = true then { st1 with rto := 3000, shortSyn := false } else st1).rto ≤ 60000 := by
    intro st1 h1 b
    cases b
    · exact h1
    · show (0 : Rat) ≤ 3000 ∧ (3000 : Rat) ≤ 60000
      norm_num
  obtain ⟨q, e⟩ := pe
  unfold rtoStep
  dsimp only
  apply hst1
  cases e with
  | rtt t r =>
    dsimp only
    split <;> exact hb _
  | rttCleared t => exact h
  | timerExpired t =>
    dsimp only
    split
    · simp only [hcap]
      exact ⟨le_min (by norm_num) (by linarith [h.1]), min_le_left _ _⟩
    · exact h
  | _ => exact h

/-- The RTO after any log is between 0 and the 60 s cap (RFC 6298 section 2.5). -/
theorem rtoAfter_range {M : Type} (a : Agreed) (tr : List (Entry M)) :
    0 ≤ (rtoAfter tcpEndpointConfig.rto a tr).rto ∧
      (rtoAfter tcpEndpointConfig.rto a tr).rto ≤ 60000 := by
  unfold rtoAfter
  generalize prefixes tr = ps
  suffices hs : ∀ st : RtoState, 0 ≤ st.rto ∧ st.rto ≤ 60000 →
      0 ≤ (ps.foldl (rtoStep tcpEndpointConfig.rto a) st).rto ∧
        (ps.foldl (rtoStep tcpEndpointConfig.rto a) st).rto ≤ 60000 from
    hs _ (by show (0 : Rat) ≤ 1000 ∧ (1000 : Rat) ≤ 60000; norm_num)
  induction ps with
  | nil => intro st h; exact h
  | cons pe ps ih => intro st h; exact ih _ (rtoStep_range a st pe h)

/-- The log observations kept by the emitted timer, congestion and report
entries. The timer, congestion, ECN and Karn fields use their own step facts. -/
def backoffKept : List Obs :=
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .released, .syns,
    .stateFlags, .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .stall,
    .pfx, .pathRoom, .ackAllowance, .listenCarried, .settingsRead, .windowProbes, .newest]

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}

theorem listen_sync_backoff {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)} {inc' : Inc Msg}
    (four : HasFourTuple r.state) (state : Part.state.Same r row) :
    Fld.listen_sync.holds deviceMtu lwB lwE l' nm row inc' := by
  have sameState : row.state = r.state := state
  intro listen
  rw [← sameState, listen] at four
  exact False.elim four

theorem ack_timer_unacked_backoff {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)} {inc' : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (state : Part.state.Same r row) (unacked : Part.recvUnack.Same r row)
    (timer : row.timers.ack = seq.FAR ∨ row.timers.ack = r.timers.ack) :
    Fld.ack_timer_unacked.holds deviceMtu lwB lwE l' nm row inc' := by
  have sameState : row.state = r.state := state
  have sameUnacked : row.recv.unacknowledged = r.recv.unacknowledged := unacked
  simp only [Fld.holds, sameState, sameUnacked]
  intro four nonsyn finite
  exact hrm.ack_timer_unacked four nonsyn (fun oldFar =>
    finite (timer.elim id (fun sameTimer => sameTimer.trans oldFar)))

theorem alive_sync_backoff {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)} {inc' : Inc Msg}
    (unchanged : ∀ p, p ∉ TcpLayerTopTimersTickRtoShape.backoffChangedParts → p.Same r row)
    (outstanding : r.send.una.val < r.send.max.val)
    (advance : r.keep_alive_from.val ≤ row.keep_alive_from.val)
    (lastKeep : row.last_keep_alive = r.last_keep_alive)
    (before : Fld.alive_sync.holds deviceMtu lwB lwE l' nm r inc') :
    Fld.alive_sync.holds deviceMtu lwB lwE l' nm row inc' := by
  have state : row.state = r.state := unchanged .state (by decide)
  have probes : row.probes_unanswered = r.probes_unanswered := unchanged .probesUnanswered (by decide)
  have idle : row.idle = r.idle := unchanged .idle (by decide)
  have heard : row.last_heard = r.last_heard := unchanged .lastHeard (by decide)
  have window : row.send.window = r.send.window := unchanged .sendWindow (by decide)
  have answered : row.probe_answered = r.probe_answered := unchanged .probeAnswered (by decide)
  have una : row.send.una = r.send.una := unchanged .sendUna (by decide)
  have sendMax : row.send.max = r.send.max := unchanged .sendMax (by decide)
  simp only [Fld.holds, state, probes, idle, heard, window, answered, una, sendMax]
  intro four
  obtain ⟨probeCount, times, probeAnswer⟩ := before four
  refine ⟨probeCount, ?_, probeAnswer.1, by rw [lastKeep]; exact probeAnswer.2.1, fun _ empty => ?_⟩
  rotate_left 1
  · exact absurd (congrArg UScalar.val empty) (by omega)
  intro on
  obtain ⟨lastHeard, keepFrom, lastKeepIn⟩ := times on
  exact ⟨lastHeard, fun x member => le_trans (keepFrom x member) advance,
    fun t observed => le_trans (lastKeepIn t observed) advance⟩

theorem ack_allowance_sync_backoff {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)} {inc' : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (unchanged : ∀ p, p ∉ TcpLayerTopTimersTickRtoShape.backoffChangedParts → p.Same r row)
    (cause : row.ack_owed = true → r.ack_owed = true ∨ r.timers.ack ≠ seq.FAR)
    (before : Fld.ack_allowance_sync.holds deviceMtu lwB lwE l' nm r inc') :
    Fld.ack_allowance_sync.holds deviceMtu lwB lwE l' nm row inc' := by
  have state : row.state = r.state := unchanged .state (by decide)
  have unacked : row.recv.unacknowledged = r.recv.unacknowledged := unchanged .recvUnack (by decide)
  have buffer : row.recv_buffer = r.recv_buffer := unchanged .recvBuffer (by decide)
  have edge : row.recv.edge = r.recv.edge := unchanged .recvEdge (by decide)
  have next : row.recv.next = r.recv.next := unchanged .recvNext (by decide)
  have agreed : row.agreed = r.agreed := unchanged .agreed (by decide)
  simp only [Fld.holds, OfferOpens, state, unacked, buffer, edge, next, agreed]
  intro four nonsyn
  obtain ⟨allowance, zero, oldOwed⟩ := before four nonsyn
  refine ⟨allowance, zero, ?_⟩
  intro owed
  rcases cause owed with pending | finite
  · exact oldOwed pending
  · exact Or.inl (le_trans (hrm.ack_timer_unacked four nonsyn finite) allowance)

theorem ack_owed_read_backoff {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)} {inc' : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (unchanged : ∀ p, p ∉ TcpLayerTopTimersTickRtoShape.backoffChangedParts → p.Same r row)
    (cause : row.ack_owed = true → r.ack_owed = true ∨ r.timers.ack ≠ seq.FAR)
    (allow : Fld.ack_allowance_sync.holds deviceMtu lwB lwE l' nm r inc')
    (before : Fld.ack_owed_read.holds deviceMtu lwB lwE l' nm r inc') :
    Fld.ack_owed_read.holds deviceMtu lwB lwE l' nm row inc' := by
  have state : row.state = r.state := unchanged .state (by decide)
  simp only [Fld.holds, state] at allow before ⊢
  intro four nonsyn owed h0 hno
  rcases cause owed with pending | finite
  · exact before four nonsyn pending h0 hno
  · have hpos := hrm.ack_timer_unacked four nonsyn finite
    have hle := (allow four nonsyn).1
    omega

/-- A timeout keeps an owed ACK and puts an owed SYN,ACK back at ISS. It owes no `.ackData`:
that is owed only with nothing outstanding. -/
theorem owed_sync_backoff {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)} {inc' : Inc Msg}
    (unchanged : ∀ p, p ∉ TcpLayerTopTimersTickRtoShape.backoffChangedParts → p.Same r row)
    (issUna : r.send.iss.val ≤ r.send.una.val) (unaNext : r.send.una.val ≤ r.send.next.val)
    (keepOwed : r.ack_owed = true → row.ack_owed = true)
    (next : row.send.next = (if r.send.una = r.send.iss then r.send.iss else r.send.una))
    (outstanding : r.send.una.val < r.send.max.val)
    (before : Fld.owed_sync.holds deviceMtu lwB lwE l' nm r inc') :
    Fld.owed_sync.holds deviceMtu lwB lwE l' nm row inc' := by
  have state : row.state = r.state := unchanged .state (by decide)
  have recvNext : row.recv.next = r.recv.next := unchanged .recvNext (by decide)
  have recvEdge : row.recv.edge = r.recv.edge := unchanged .recvEdge (by decide)
  have iss : row.send.iss = r.send.iss := unchanged .sendIss (by decide)
  simp only [Fld.holds, state, recvNext, recvEdge, iss]
  intro four reply member
  rcases before four reply member with ⟨n, received, ack, seq⟩ | ⟨-, -, sent⟩ | ⟨syn, oldNext⟩
  · exact Or.inl ⟨n, received, keepOwed ack, seq⟩
  · have same := congrArg UScalar.val sent.2.1
    omega
  · have synUna : r.send.una = r.send.iss := by
      apply UScalar.eq_of_val_eq
      rw [oldNext] at unaNext
      exact Nat.le_antisymm unaNext issUna
    exact Or.inr (Or.inr ⟨syn, by rw [next, ite_eq_left synUna]⟩)

/-- The timeout deactivates sampling and leaves an expiry after every
earlier original send that still covers outstanding data. -/
theorem karn_sync_backoff {row : conn.Conn Bf Rn}
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool)
    (active : row.karn.active = false) :
    Fld.karn_sync.holds deviceMtu lwB lwE l nm row
      (Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry)) := by
  simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry]
  intro _
  refine ⟨?_, ?_⟩
  · intro h
    rw [active] at h
    cases h
  intro _ _ i s more _ read _ _ _ y _ _ _
  have old : i < (entries inc.log).length := by
    by_contra outside
    have suffix : (rtoBackoffEntries t cong cr na rep : List (Entry Msg))[i - (entries inc.log).length]? =
        some (.sent s more) := by
      simpa only [List.getElem?_append_right (Nat.le_of_not_gt outside)] using read
    exact backoff_noSent _ (List.mem_of_getElem? suffix) s more rfl
  right
  refine ⟨(entries inc.log).length, Entry.timerExpired t, old, ?_, ?_, trivial⟩
  · rw [rtoBackoffEntries_eq]
    simp
  · rw [List.getElem?_append_right (le_refl _), Nat.sub_self, rtoBackoffEntries_eq]
    rfl

/-- A due timer moves forward, while the last transmission of SND.UNA
remains the same across the expiry and report entries. -/
theorem retrans_timer_ge_lastSend_backoff {row : conn.Conn Bf Rn} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (unchanged : ∀ p, p ∉ TcpLayerTopTimersTickRtoShape.backoffChangedParts → p.Same r row)
    (due : r.timers.retransmit.val ≤ now.val) (finite : r.timers.retransmit.val < seq.FAR.val)
    (deadline : row.timers.retransmit.val = min (now.val + row.rtt.rto.val) seq.FAR.val)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l nm row
      (Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry)) := by
  have state : row.state = r.state := unchanged .state (by decide)
  have una : row.send.una = r.send.una := unchanged .sendUna (by decide)
  have max : row.send.max = r.send.max := unchanged .sendMax (by decide)
  have before : r.timers.retransmit ≠ seq.FAR := fun h => by
    rw [h] at finite
    exact (Nat.lt_irrefl _ finite)
  have advance : r.timers.retransmit.val ≤ row.timers.retransmit.val := by
    rw [deadline]
    exact le_min (by omega) (Nat.le_of_lt finite)
  simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
    lastSend_backoff, state, una, max]
  intro four _ outstanding t0 r0 sent
  exact le_trans (hrm.retrans_timer_ge_lastSend four before outstanding t0 r0 sent)
    (Nat.cast_le.mpr advance)

/-- The actual backoff and its recorded expiry preserve the estimate. -/
theorem estimate_containment_backoff {row : conn.Conn Bf Rn}
    (now : U64)
    (native : (RttProofs.tcp row.rtt).estimate = (RttProofs.tcp r.rtt).estimate)
    (outstanding : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = true)
    (before : RttSpec.Precision.ContainsEstimate (RttProofs.tcp r.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate) :
    let es := rtoEntries inc r row.congestion now
    let after := Inc.appendOwn inc (es.map Ev.entry)
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate := by
  simp only [appendOwn_agreed, appendOwn_entries, entries_map_entry, rtoEntries,
    rtoAfter_backoff, TcpLayerTopTimersTickRto.rtoAfter_snoc_timerExpired _ _ _ _ outstanding, native]
  exact before

open TcpLayerTopTimersTickRtoRmiLog in
/-- The R1 report after an expiry that reached the counted R1 threshold
starts the stall's report position. -/
theorem report_stall_after_expiry (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Msg))
    (y : UInt32) (t : Nat) (cong : Option CongestionVars) (cr na : Bool)
    (out : outstanding (sndState a (proj tr)) y = true)
    (hit : reached a (tr ++ [.timerExpired t]) y t (thresholds cfg a tr y).1 = true) :
    let after := tr ++ rtoBackoffEntries t cong cr na true
    ∃ k, sameStall a after y k after.length ∧
      reached a (after.take k) y t (thresholds cfg a (after.take k) y).1 = true ∧
      after[k]? = some (.report t .excessiveRetransmission) := by
  dsimp only
  let suffix : List (Entry Msg) := rtoBackoffEntries t cong cr na false
  let before := tr ++ suffix
  let report : Entry Msg := .report t .excessiveRetransmission
  have split : tr ++ rtoBackoffEntries t cong cr na true = before ++ [report] := by
    simp [before, suffix, report, rtoBackoffEntries_eq, backoffRest, List.append_assoc]
  rw [split]
  have takeBefore : (before ++ [report]).take before.length = before := List.take_left' rfl
  have entry : (before ++ [report])[before.length]? = some report := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have quiet : ∀ e ∈ suffix, StallQuiet e := fun _ mem => stallQuiet_of_backoff mem
  have unchanged : sndState a (proj before) = sndState a (proj tr) :=
    sndState_append_nonTxRx a suffix tr (fun e mem => (quiet e mem).1)
  have sndReport : sndState a (proj (before ++ [report])) = sndState a (proj before) := by
    apply sndState_append_nonTxRx
    intro e mem
    rw [List.mem_singleton] at mem
    subst e
    have inBackoff : report ∈ (rtoBackoffEntries t cong cr na true : List (Entry Msg)) := by
      rw [rtoBackoffEntries_eq]
      simp [backoffRest, report]
    exact backoff_nonTxRx inBackoff
  obtain ⟨threshold, _, _, _⟩ := stall_append cfg a y t suffix tr quiet out
  refine ⟨before.length, ⟨by simp, ?_, ?_⟩, ?_, entry⟩
  · intro l hlo hhi
    have length : (before ++ [report]).length = before.length + 1 := by simp
    rw [List.take_length, sndReport]
    by_cases atReport : l = before.length
    · rw [atReport, takeBefore, unchanged]
      exact ⟨out, rfl⟩
    · have atEnd : l = (before ++ [report]).length := by omega
      rw [atEnd, List.take_length, sndReport, unchanged]
      exact ⟨out, rfl⟩
  · intro l rx more hlo hhi received _ _
    have atReport : l = before.length := by
      simp only [List.length_append, List.length_singleton] at hhi
      omega
    rw [atReport, entry] at received
    change some (Entry.report t .excessiveRetransmission) = some (.received rx more) at received
    cases received
  · rw [takeBefore]
    change reached a (tr ++ suffix) y t (thresholds cfg a (tr ++ suffix) y).1 = true
    rw [threshold]
    have outAfter : outstanding (sndState a (proj (tr ++ [.timerExpired t]))) y = true := by
      rw [TcpLayerTopTimersTickRfc.proj_snoc_timerExpired]
      exact out
    have restQuiet : ∀ e ∈ (backoffRest t cong cr na false : List (Entry Msg)), StallQuiet e :=
      fun _ mem => stallQuiet_of_backoff (t := t) (cong := cong) (cr := cr) (na := na)
        (rep := false) (by rw [rtoBackoffEntries_eq]; exact List.mem_cons_of_mem _ mem)
    have restFacts := stall_append (M := Msg) cfg a y t (backoffRest t cong cr na false)
      (tr ++ [Entry.timerExpired t])
    obtain ⟨_, _, _, reachesRest⟩ := restFacts restQuiet outAfter
    have eqSuffix : tr ++ suffix = (tr ++ [.timerExpired t]) ++ backoffRest t cong cr na false := by
      simp [suffix, rtoBackoffEntries_eq]
    rw [eqSuffix]
    exact reachesRest _ hit

/-- FlightSize (RFC 5681 §2) of the protocol log is SND.MAX - SND.UNA of the row. -/
theorem flightSize_of_row (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826) :
    flightSize inc.agreed inc.proto = r.send.max.val - r.send.una.val := by
  obtain ⟨h1, h2, h3, _⟩ := hrm.snd_sync hft (by omega)
  unfold flightSize
  dsimp only
  rw [h1, h2, h3]
  simp only [Option.isSome_some, ↓reduceIte, UInt32.toNat_sub, UInt32.toNat_ofNat', Nat.reducePow]
  omega

/-- The per-position relation supplies the repeated-timeout test whenever
there is outstanding sequence space. -/
theorem resent_by_timer_of_range (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (four : HasFourTuple r.state) (issUna : r.send.iss.val ≤ r.send.una.val)
    (outstanding : r.send.una.val < r.send.max.val)
    (flight : r.send.max.val - r.send.una.val ≤ 1073741826)
    (range : TimerResentRange r inc) : ResentByTimerSync r inc := by
  intro _
  obtain ⟨iss, una, maxSent, _⟩ := hrm.snd_sync four (by omega)
  have different : UInt32.ofNat r.send.una.val ≠ UInt32.ofNat r.send.max.val := by
    intro same
    have width := TcpLayerTopDataProcPos.ofNat32_sub_toNat
      (Nat.le_of_lt outstanding) (by omega : r.send.max.val - r.send.una.val < 4294967296)
    rw [← same] at width
    simp at width
    omega
  have first : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat r.send.una.val) := by
    unfold earliestOutstanding
    dsimp only
    rw [iss, una, maxSent]
    simp [different]
  unfold resentByTimer
  rw [show proj (entries inc.log) = inc.proto from rfl, first]
  exact range r.send.una.val le_rfl outstanding

/-- A current lifted position remains outstanding in the canonical send
state, including when the outstanding interval crosses wire zero. -/
theorem outstanding_pos_of_row (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (four : HasFourTuple r.state) (issUna : r.send.iss.val ≤ r.send.una.val)
    (flight : r.send.max.val - r.send.una.val ≤ 1073741826)
    {pos : Nat} (start : r.send.una.val ≤ pos) (finish : pos < r.send.max.val) :
    TcpProtoSpec.outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat pos) = true := by
  obtain ⟨iss, una, maxSent, _⟩ := hrm.snd_sync four (by omega)
  exact TcpLayerTopDataProcPos.outstanding_of_lifted iss una maxSent (by omega) start finish

/-- The emitted sequence and length determine retransmission coverage
on the lifted outstanding interval, including across a wire wrap. -/
theorem retransmits_of_plan (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (four : HasFourTuple r.state) (issUna : r.send.iss.val ≤ r.send.una.val)
    (flight : r.send.max.val - r.send.una.val ≤ 1073741826)
    (x : Tx) (seqNo endSeq pos : Nat)
    (stream : streamSend inc.agreed inc.proto x.seg = true)
    (wireSeq : x.seg.header.seq = UInt32.ofNat seqNo)
    (wireLen : x.seg.segLen = endSeq - seqNo)
    (len : endSeq - seqNo < 2147483648)
    (planLo : r.send.una.val ≤ seqNo) (planHi : seqNo ≤ r.send.max.val)
    (start : r.send.una.val ≤ pos) (finish : pos < r.send.max.val) :
    retransmits inc.agreed inc.proto x.seg (UInt32.ofNat pos) =
      decide (seqNo ≤ pos ∧ pos < endSeq) := by
  unfold retransmits
  rw [outstanding_pos_of_row hrm four issUna flight start finish, stream]
  simpa only [Bool.true_and, Bool.and_true] using
    TcpLayerTopDataProcPos.occupies_of_lifted_window x.seg wireSeq wireLen flight len planLo planHi start finish

#print axioms retransmits_of_plan

/-- At an old outstanding position, the row's run and the protocol's append agree when a timer resend starts in
the run or right after it. -/
theorem timer_resent_position_sent (a : Agreed) (tr : List (Entry Msg))
    (x : Tx) (more : SendMore) (cold : conn.SendCold) (una iss seqNo prevMax endSeq window : U64)
    (synFlags : U8) (inTimeout : Bool) (pos : Nat)
    (start : una.val ≤ pos) (finish : pos < prevMax.val)
    (old : (timerResentPosition a tr (UInt32.ofNat pos)).2 = decide (InRun cold.timer_resent pos))
    (active : (timerResentPosition a tr (UInt32.ofNat pos)).1 = inTimeout)
    (cover : retransmits a (proj tr) x.seg (UInt32.ofNat pos) =
      decide (seqNo.val ≤ pos ∧ pos < endSeq.val))
    (permitted : (!zeroWindowRegime a (proj tr) || x.seg.header.flags.syn) =
      decide (0 < window.val ∨ synFlags ≠ 0#u8 ∨ una = iss))
    (within : cold.timer_resent.start.val ≤ una.val + 1)
    (adjacent : TcpLayerTopTimersEmitSent.ByTimer una iss seqNo prevMax endSeq window synFlags inTimeout →
      una.val ≤ seqNo.val ∧ seqNo.val ≤ max (una.val + 1) cold.timer_resent.end.val) :
    (timerResentPosition a (tr ++ [.sent x more]) (UInt32.ofNat pos)).2 =
      decide (InRun (TcpLayerTopTimersEmitSent.timerResentAfter cold
        una iss seqNo prevMax endSeq window synFlags inTimeout) pos) := by
  rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_sent]
  dsimp only
  rw [active, old, cover, permitted]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [TcpLayerTopTimersEmitSent.timerResentAfter_covers start finish within adjacent]
  constructor
  · rintro (kept | ⟨⟨on, leftEdge, rightEdge⟩, allow⟩)
    · exact Or.inl kept
    · exact Or.inr ⟨⟨on, by omega, by omega, allow⟩, leftEdge, rightEdge⟩
  · rintro (kept | ⟨⟨on, _, _, allow⟩, leftEdge, rightEdge⟩)
    · exact Or.inl kept
    · exact Or.inr ⟨⟨on, leftEdge, rightEdge⟩, allow⟩

/-- **The CWR reduction after the expiry** keeps the protocol log valid. -/
theorem rto_cwnd_valid {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hntw : r.state ≠ .TimeWait)
    (hvu : ValidTraceUntimed cfgOf secret net 0 inc.agreed inc.proto)
    (ht : ∀ ev ∈ inc.proto, ev.time ≤ now.val) :
    ValidTraceUntimed cfgOf secret net 0 inc.agreed
      (proj (entries inc.log) ++ [.cwndReduced now.val]) := by
  obtain ⟨htw, _, hla, hfa⟩ := hrm.state_sync hft
  refine TcpLayerTopTimersAuxRfc.validTraceUntimed_snoc_cwndReduced cfgOf secret net 0 inc.agreed
    inc.proto now.val hvu ht hrm.not_ended hrm.not_awaiting_rst hrm.not_pending_abort ?_ ?_
  · rintro ⟨h1, h2⟩
    rw [hla] at h1
    rw [hfa] at h2
    cases hs : r.state <;> simp [hs] at h1 h2
  · rintro ⟨h1, _⟩
    rw [htw] at h1
    cases hs : r.state <;> simp [hs] at h1
    exact hntw hs

end

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickSlot

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- An active row's saved loss flight is read at the actual entry in its
valid log. The ordinary flight bound therefore applies at that earlier prefix. -/
theorem saved_flight_from_log {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm r inc)
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (valid : inc.Ok cfgOf secret 0 tcpEndpointConfig offer handed)
    (four : HasFourTuple r.state) (opened : established inc.agreed inc.proto = true)
    (fast : r.congestion.recovery = .Fast) : r.send_cold.loss_flight.val ≤ 1073741821 := by
  obtain ⟨_, _, _, _, _, fastEq, recovery, episodeSync, _⟩ := hrm.cong_sync four opened
  have active : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases fastEq.mp fast with recovering | episode
    · exact recovery recovering
    · exact episode
  obtain ⟨ep, recorded⟩ := Option.isSome_iff_exists.mp active
  have saved := (episodeSync ep recorded).2.1
  obtain ⟨before, _, _, occurrence, readFlight⟩ :=
    lossEpisode_flight_source inc.agreed (entries inc.log) recorded
  obtain ⟨rest, log⟩ := TcpProtoSpec.SendStream.prefixes_split occurrence
  obtain ⟨net, _, _, endpoint⟩ := valid
  have wire := endpoint.2.2.2.2.1
  have beforeEvents : ∀ pe ∈ withPrefix (proj before), EventOk net (cfgOf secret) inc.agreed pe := by
    intro pe member
    apply wire.2.2.2.2.2.2.2.2.2.2
    rw [log, TcpProtoSpec.SendStream.proj_append]
    exact TcpProtoSpec.SendStream.withPrefix_append_mem member
  rw [← saved, readFlight]
  unfold flightSize
  dsimp only
  split
  · rename_i selected
    have width := TcpLayerTopDataUserHelpers.sndFlight_le_window_max_of_eventOk beforeEvents selected
    have control : (if (ourFinSeq (proj before)).isSome then (1 : Nat) else 0) ≤ 1 := by
      split <;> decide
    exact width.trans (by omega)
  · omega

#print axioms saved_flight_from_log

/-- A send from SND.NXT moves the cursor and the end of what the timer sent again together: it goes with an open
window, carries the SYN, or is the probe of a closed window. An empty segment moves neither. -/
theorem timer_resend_cursor_sent {old row : conn.Conn Bf Rn} (seqNo endSeq : U64)
    (synFlags : U8) (prior : TimerResendCursor old)
    (phase : row.congestion.recovery = old.congestion.recovery)
    (resend : row.resend = .No ∨ (row.resend = old.resend ∧ endSeq = seqNo))
    (una : row.send.una = old.send.una) (iss : row.send.iss = old.send.iss)
    (rxt : row.send_cold.rxt = old.send_cold.rxt ∨
      (endSeq ≠ seqNo ∧ row.send_cold.rxt.val ≤ endSeq.val))
    (next : row.send.next.val =
      if endSeq = seqNo then old.send.next.val else max endSeq.val old.send.next.val)
    (maxSent : row.send.max.val = max endSeq.val old.send.max.val)
    (planBound : seqNo.val ≤ old.send.max.val) (endBound : seqNo.val ≤ endSeq.val)
    (starts : endSeq ≠ seqNo → seqNo = old.send.next ∨
      seqNo.val ≤ max old.send.una.val old.send_cold.timer_resent.end.val)
    (permitted : endSeq ≠ seqNo → endSeq.val < old.send.max.val →
      0 < old.send.window.val ∨ synFlags ≠ 0#u8 ∨ old.send.una = old.send.iss ∨
        endSeq.val ≤ old.send.una.val + 1)
    (frontier : old.congestion.recovery = .Timeout →
      row.send_cold.timer_resent =
        TcpLayerTopTimersEmitSent.timerResentAfter old.send_cold old.send.una old.send.iss
          seqNo old.send.max endSeq old.send.window synFlags true) :
    TimerResendCursor row := by
  intro active
  rw [phase] at active
  obtain ⟨owed, rxtNext, oldCursor⟩ := prior active
  by_cases empty : endSeq = seqNo
  · rw [ite_eq_left empty] at next
    have sameNext : row.send.next = old.send.next := UScalar.eq_of_val_eq next
    have sameMax : row.send.max.val = old.send.max.val := by rw [maxSent, empty, Nat.max_eq_right planBound]
    have sameRun := frontier active
    rw [empty, TcpLayerTopTimersEmitSent.timerResentAfter_empty] at sameRun
    rw [sameNext, una, iss, sameMax, sameRun, rxt.resolve_right (fun used => used.1 empty)]
    refine ⟨?_, rxtNext, oldCursor⟩
    rcases resend with none | ⟨same, -⟩
    · exact .inl none
    · rwa [same]
  · rw [ite_eq_right empty] at next
    have used : seqNo.val < endSeq.val :=
      Nat.lt_of_le_of_ne endBound (fun same => empty (UScalar.eq_of_val_eq same.symm))
    refine ⟨.inl (resend.resolve_right fun kept => empty kept.2), fun acked => ?_, fun within => ?_⟩
    · rw [una, iss] at acked
      have kept := rxtNext acked
      rcases rxt with same | ⟨-, moved⟩
      · rw [same]
        omega
      · omega
    · have below := oldCursor (by omega)
      have start : seqNo.val ≤ max (old.send.una.val + 1) old.send_cold.timer_resent.end.val := by
        rcases starts empty with atNext | known
        · rwa [atNext]
        · omega
      rw [frontier active, una]
      unfold TcpLayerTopTimersEmitSent.timerResentAfter
      by_cases goes : TcpLayerTopTimersEmitSent.ByTimer old.send.una old.send.iss seqNo old.send.max endSeq
          old.send.window synFlags true
      · rw [ite_eq_left goes]
        unfold TcpEffect.joinedRun
        split
        · next behind =>
          have behind : old.send_cold.timer_resent.end.val ≤ old.send.una.val := behind
          simp only [TcpEffect.lesser_val]
          omega
        · simp only [TcpEffect.lesser_val, TcpEffect.greater_val]
          omega
      · have probe : endSeq.val ≤ old.send.una.val + 1 := by
          rcases permitted empty (by omega) with window | syn | unacked | probe
          · exact absurd ⟨rfl, by omega, used, .inl window⟩ goes
          · exact absurd ⟨rfl, by omega, used, .inr (.inl syn)⟩ goes
          · exact absurd ⟨rfl, by omega, used, .inr (.inr unacked)⟩ goes
          · exact probe
        rw [ite_eq_right goes]
        omega

#print axioms timer_resend_cursor_sent

/-- Two lifted positions less than 2^31 apart are ordered by `lt32` as numbers. -/
theorem lt32_ofNat_of_lt (a b : Nat) (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

/-- A function of either branch of a condition with the same value. -/
theorem ite_apply_eq {α β : Type} (f : α → β) {c : Prop} {inst : Decidable c} {a b : α} {x : β}
    (ha : f a = x) (hb : f b = x) : f (@ite α c inst a b) = x := by
  split
  · exact ha
  · exact hb

/-- The tick's retransmission timer is due with nothing outstanding and no
ECN hold: the native tick runs `retransmit_timeout` on a waiting deferred
first send (its R2 check or its waiting backoff). -/
structure TickDeferredDue {B E : Type} (r : conn.Conn B E) (now : U64) : Prop where
  time_wait_not_due : ¬ TcpLayerTopTimersTickReturnRun.TwDue r now
  wake_due : r.timers.wake.val ≤ now.val ∧ r.timers.wake.val < seq.FAR.val
  idle_kept : TcpLayerTopTimersTickCalmIdle.IdleNoClose r now
  retransmit_due : r.timers.retransmit.val ≤ now.val ∧ r.timers.retransmit.val < seq.FAR.val
  no_outstanding : ¬ r.send.una.val < r.send.max.val
  timer_unheld : r.ecn.timer_hold = false
  orphan_not_due : TcpEffect.isFinWait2Due r now ≠ true

/-- The native pacing timer is due while the retained first handoff waits. -/
def TickHeldDeferred {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  TcpLayerTopTimersTickEcnShape.TickEcnRelease row now ∧ row.retrans.first_handoff = .Deferred

/-- The retained deadline is itself reached as the native pacing hold releases. -/
def DeferredDeadlineDue {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  row.retrans.retry_since.val + row.rtt.rto.val ≤ now.val ∧
  row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val

theorem onTime_no_events (l : List (CallsEv Msg)) (t : Nat) :
    Machines.Calls.OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [] t t := by
  intro recoverable
  simpa only [List.append_nil] using recoverable

end

#print axioms timer_resent_range_backoff
#print axioms flightSize_of_row
#print axioms resent_by_timer_of_range
#print axioms outstanding_pos_of_row
#print axioms timer_resent_position_sent
#print axioms rto_cwnd_valid
#print axioms resentByTimerSync_backoff
#print axioms listen_sync_backoff
#print axioms ack_timer_unacked_backoff
#print axioms alive_sync_backoff
#print axioms ack_allowance_sync_backoff
#print axioms owed_sync_backoff
#print axioms karn_sync_backoff
#print axioms retrans_timer_ge_lastSend_backoff
end TcpLayerTopTimersTickRtoOk
