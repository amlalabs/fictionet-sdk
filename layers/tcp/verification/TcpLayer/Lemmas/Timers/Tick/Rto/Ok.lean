import TcpLayer.Lemmas.Frame.Reads
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Stream.Closed
import TcpLayer.Lemmas.Stream.Closed.Tim
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Return.Events
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.RetransObs
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Close.Idle
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rel
import TcpLayer.Lemmas.Timers.Tick.Close.R2
import TcpLayer.Lemmas.Timers.Tick.Return.Out
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Timers.Progress
import TcpLayer.Lemmas.Data.General.Defs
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
to the end of the row's recorded timer retransmissions.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond)
open TcpLayerTopTimersTickRtoShape (CongestionBackoff RtoR2Hit)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickReads (extendMany extendMany_log)
open TcpLayerTopTimersTickRto (rtoExpiryCount)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoOk

/-- The log and row agree whether the earliest outstanding position has
already been resent by a retransmission timer. -/
def ResentByTimerSync {Bf Rn : Type} (r : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  established inc.agreed inc.proto = true →
    resentByTimer inc.agreed (entries inc.log) =
      decide (r.send.una < r.send_cold.timer_resent_end)

/-- The lifted outstanding interval agrees with the retransmission log at
every position that can become SND.UNA on a later acknowledgment. -/
def TimerResentRange {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  ∀ pos, row.send.una.val ≤ pos → pos < row.send.max.val →
    (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat pos)).2 =
      decide (pos < row.send_cold.timer_resent_end.val)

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
      r.congestion.mss.val ≤ smssCap lcfg net inc.agreed (entries inc.log))

/-- A timeout changes neither the range nor the evidence for any emitted resend. -/
theorem timer_resent_range_backoff {Bf Rn : Type} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (range : TimerResentRange r inc)
    (una : row.send.una = r.send.una) (maxSent : row.send.max = r.send.max)
    (endResent : row.send_cold.timer_resent_end = r.send_cold.timer_resent_end)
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
    (frontier : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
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
    TcpLayerTopTimersTickRtoRmiLog.resentByTimer_backoff, una, frontier]
  exact synced establishedBefore

open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv toHostLog_closeEvs)
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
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
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .syns,
    .stateFlags, .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .stall,
    .pfx, .pathRoom, .ackAllowance, .listenCarried, .settingsRead, .probeLatch, .newest]

theorem backoff_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool)
    (started : phase inc.agreed inc.proto ≠ .start)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep)
      inc.start.isReopened) :
    let es := TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep
    ∀ o ∈ backoffKept, o.Kept nm l inc (l ++ es.map (closeEv nm inc.pair)) (es.map Ev.entry) := by
  dsimp only
  set es : List (Entry Msg) := TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep
  have hentries : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hproj : proj (entries inc.log ++ es) = cwOpt cr t inc.proto :=
    proj_backoff (entries inc.log) t cong cr na rep
  have hproto : (Inc.appendOwn inc (es.map Ev.entry)).proto = cwOpt cr t inc.proto := by
    change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
    rw [hentries, hproj]
  have hnoOpen : ∀ e ∈ es.map Ev.entry, e.isOpen = false := by
    intro e he
    obtain ⟨entry, member, rfl⟩ := List.mem_map.1 he
    rcases mem_backoff member with rfl | ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl
  intro o kept
  cases o <;>
    first
    | exact False.elim ((by decide : _ ∉ backoffKept) kept)
    | simp only [Obs.Kept, keptOf, appendOwn_agreed, appendOwn_start, hentries, hproto]
  case settingsRead =>
    apply settingsReads_append_noSettings
    intro entry member
    rcases mem_backoff member with rfl | ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl
  case newest =>
    intro y h
    cases cr
    · exact h
    · rwa [show cwOpt true t inc.proto = inc.proto ++ [.cwndReduced t] from rfl,
        TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at h
  case probeLatch =>
    cases cr
    · exact id
    · show probeLatched inc.agreed inc.proto = true →
        probeLatched inc.agreed (inc.proto ++ [.cwndReduced t]) = true
      rw [probeLatched_snoc_of _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h)]
      exact id
  case names =>
    rw [toHostLog_append]
    exact fun _ member => names_subset_append _ _ member
  case awaits =>
    rw [toHostLog_append, toHostLog_closeEvs]
    apply awaitsAt_append_conns
    intro tag member
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 member
    rcases mem_backoff he with rfl | ⟨c, rfl⟩ | rfl | rfl | rfl <;> rfl
  case live =>
    refine ⟨by rw [ended_cw]; exact id, by rw [awaitingRstClose_cw]; exact id,
      pendingAbort_cw _ _ _ _, by rw [abortCall_backoff]; exact id, ?_⟩
    unfold connectionLive
    rw [openCall_backoff, hproj, phase_cw, ended_cw]
    exact id
  case owed => exact owedReplies_cw _ _ _ _
  case obl => exact fun _ => obligations
  case bytesSent => exact congrFun (bytesSent_cw _ _ _)
  case phase => exact phase_cw _ _ _ _
  case calls =>
    refine ⟨?_, ?_, closeCall_backoff _ _ _ _ _ _, ?_⟩
    · unfold listening
      rw [lastCall_backoff, hproj, ended_cw, peerSyn_cw, ourSyns_cw]
      rfl
    · rw [appendOwn_log]
      exact TcpLayerTopTimersTickReads.listens_append_noOpen _ _ hnoOpen
    · simp only [es, nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
        diffservNow, ttlNow, openedPassively, lastCall_backoff, and_self]
  case syns =>
    simp only [ourSyns_cw, peerSyns_cw, peerSyn_cw, passiveOpen_cw, crossingSyns_cw,
      crossingOptionsSettled_cw, established_cw, and_self]
  case stateFlags =>
    simp only [timeWait_cw, closing_cw, lastAck_cw, ourFinAcked_cw, and_self]
  case snd =>
    exact ⟨sndState_cw _ _ _ _, ourFinSeq_cw _ _ _, sentBefore_cw _ _ _ _,
      ackedStreamOffset_cw _ _ _ _⟩
  case streams =>
    simp only [es, sendStream_backoff, written_backoff, sentNew_backoff, receivedStream_backoff,
      urgentEndOffset_backoff, and_self]
  case rcv =>
    simp only [receiveState_cw, peerFinSeq_cw, rcvUpOffset_cw, rcvdData_cw,
      peerOctets_cw, acceptedBytes_cw, recvOctets_cw, and_self]
  case sentAcks =>
    refine ⟨receiveState_cw _ _ _ _, ?_⟩
    intro n e _ accepted
    simpa only [SentAcksOk, sentAcks_cw] using accepted
  case ts =>
    rw [tsState_cw]
    exact ⟨id, fun state stateEq => ⟨state, stateEq, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp only [rxs_cw, and_self]
  case alive =>
    simp only [keepAlivesUnanswered_cw, lastKeepAliveTime_cw, probesAnswered_cw, and_self]
  case stall =>
    refine ⟨by rw [hproj, sndState_cw]; rfl, ?_⟩
    intro y outstandingY
    obtain ⟨_, stall, _, _⟩ :=
      stall_append tcpEndpointConfig inc.agreed y t es (entries inc.log)
        (fun _ member => stallQuiet_of_backoff member) outstandingY
    exact ⟨stall, TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet inc.agreed y es
        (entries inc.log) (fun _ member => stallQuiet_of_backoff member) outstandingY, fun k same => by
      have shape := TcpLayerTopRowRecovery.backoff_shape t cong cr na rep
      have calm : TcpLayerTopRowRecovery.Calm inc.agreed (entries inc.log) es := by
        show TcpLayerTopRowRecovery.Calm _ _ (TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep)
        rw [shape]
        exact TcpLayerTopRowRecovery.Calm.timer (TcpLayerTopRowRecovery.backoffTail_quiet t cong cr na rep)
      exact TcpLayerTopRowRecovery.sameR1Stall_append_calm calm same⟩
  case pfx => exact ⟨es, rfl⟩
  case pathRoom =>
    intro old e member time mtu kind
    rcases mem_cw cr t inc.proto member with previous | reduced
    · exact old e previous time mtu kind
    · subst e
      rcases kind with impossible | impossible <;> cases impossible
  case ackAllowance => exact ackAllowance_cw _ _ _ _
  case listenCarried =>
    rw [appendOwn_log]
    exact listenCarried_append inc.agreed es inc.log started
      (fun _ member => backoff_listenQuiet _ member)

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}

theorem listen_sync_backoff {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)} {inc' : Inc Msg}
    (four : HasFourTuple r.state) (state : Part.state.Same r row) :
    Fld.listen_sync.holds lwB lwE l' nm row inc' := by
  have sameState : row.state = r.state := state
  intro listen
  rw [← sameState, listen] at four
  exact False.elim four

theorem ack_timer_unacked_backoff {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)} {inc' : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (state : Part.state.Same r row) (unacked : Part.recvUnack.Same r row)
    (timer : row.timers.ack = seq.FAR ∨ row.timers.ack = r.timers.ack) :
    Fld.ack_timer_unacked.holds lwB lwE l' nm row inc' := by
  have sameState : row.state = r.state := state
  have sameUnacked : row.recv.unacknowledged = r.recv.unacknowledged := unacked
  simp only [Fld.holds, sameState, sameUnacked]
  intro four nonsyn finite
  exact hrm.ack_timer_unacked four nonsyn (fun oldFar =>
    finite (timer.elim id (fun sameTimer => sameTimer.trans oldFar)))

theorem alive_sync_backoff {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)} {inc' : Inc Msg}
    (unchanged : ∀ p, p ∉ TcpLayerTopTimersTickRtoShape.backoffChangedParts → p.Same r row)
    (advance : r.keep_alive_from.val ≤ row.keep_alive_from.val)
    (lastKeep : row.last_keep_alive = r.last_keep_alive)
    (before : Fld.alive_sync.holds lwB lwE l' nm r inc') :
    Fld.alive_sync.holds lwB lwE l' nm row inc' := by
  have state : row.state = r.state := unchanged .state (by decide)
  have probes : row.probes_unanswered = r.probes_unanswered := unchanged .probesUnanswered (by decide)
  have idle : row.idle = r.idle := unchanged .idle (by decide)
  have heard : row.last_heard = r.last_heard := unchanged .lastHeard (by decide)
  have window : row.send.window = r.send.window := unchanged .sendWindow (by decide)
  have answered : row.probe_answered = r.probe_answered := unchanged .probeAnswered (by decide)
  simp only [Fld.holds, state, probes, idle, heard, window, answered]
  intro four
  obtain ⟨probeCount, times, probeAnswer⟩ := before four
  refine ⟨probeCount, ?_, probeAnswer.1, by rw [lastKeep]; exact probeAnswer.2⟩
  intro on
  obtain ⟨lastHeard, keepFrom, lastKeepIn⟩ := times on
  exact ⟨lastHeard, fun x member => le_trans (keepFrom x member) advance,
    fun t observed => le_trans (lastKeepIn t observed) advance⟩

theorem ack_allowance_sync_backoff {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)} {inc' : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (unchanged : ∀ p, p ∉ TcpLayerTopTimersTickRtoShape.backoffChangedParts → p.Same r row)
    (cause : row.ack_owed = true → r.ack_owed = true ∨ r.timers.ack ≠ seq.FAR)
    (before : Fld.ack_allowance_sync.holds lwB lwE l' nm r inc') :
    Fld.ack_allowance_sync.holds lwB lwE l' nm row inc' := by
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
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (unchanged : ∀ p, p ∉ TcpLayerTopTimersTickRtoShape.backoffChangedParts → p.Same r row)
    (cause : row.ack_owed = true → r.ack_owed = true ∨ r.timers.ack ≠ seq.FAR)
    (allow : Fld.ack_allowance_sync.holds lwB lwE l' nm r inc')
    (before : Fld.ack_owed_read.holds lwB lwE l' nm r inc') :
    Fld.ack_owed_read.holds lwB lwE l' nm row inc' := by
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
    (before : Fld.owed_sync.holds lwB lwE l' nm r inc') :
    Fld.owed_sync.holds lwB lwE l' nm row inc' := by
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
    Fld.karn_sync.holds lwB lwE l nm row
      (Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry)) := by
  simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry]
  intro _
  refine ⟨?_, ?_, fun h => by rw [active] at h; cases h⟩
  · intro h
    rw [active] at h
    cases h
  intro _ _ i s more _ read _ _ y _ _ _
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
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (unchanged : ∀ p, p ∉ TcpLayerTopTimersTickRtoShape.backoffChangedParts → p.Same r row)
    (due : r.timers.retransmit.val ≤ now.val) (finite : r.timers.retransmit.val < seq.FAR.val)
    (deadline : row.timers.retransmit.val = min (now.val + row.rtt.rto.val) seq.FAR.val)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l nm row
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
private theorem estimate_containment_backoff {row : conn.Conn Bf Rn}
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

/-- The backed-off estimator follows the RFC fold at the expiry, using the
earlier samples to determine whether an unacknowledged SYN had a short RTO. -/
theorem rto_sync_backoff {row : conn.Conn Bf Rn}
    (hrm : RowMatchesInc lwB lwE l nm r inc) (state : Part.state.Same r row)
    (bounds : HasFourTuple r.state → RowBounds r)
    (hasSent : r.send.iss.val < r.send.max.val)
    (outstanding : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = true)
    (samples : RttSamplesOk inc.agreed (entries inc.log))
    (deadline : row.rtt.rto.val = min 60000 (2 * r.rtt.rto.val))
    (syn : row.rtt.short_syn_timeout =
      (r.rtt.short_syn_timeout || decide (r.send.una = r.send.iss)))
    (originSyn : (deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn) = true →
      r.send.una = r.send.iss)
    (deferredSyn : r.send.una = r.send.iss → ∀ pre, pre <+: entries inc.log →
      earliestOutstanding inc.agreed (proj pre) = none →
      ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    Fld.rto_sync.holds lwB lwE l nm row
      (Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry)) := by
  have sameState : row.state = r.state := state
  simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
    rtoAfter_backoff, sameState]
  intro four
  obtain ⟨issUna, _, _⟩ := bounds four
  obtain ⟨iss, _, _, acked, _⟩ := hrm.snd_sync four hasSent
  have awaiting : decide (r.send.una = r.send.iss) =
      awaitingSynAck inc.agreed (proj (entries inc.log)) := by
    change _ = ((sndState inc.agreed inc.proto).iss.isSome &&
      !(sndState inc.agreed inc.proto).synAcked)
    rw [iss, acked]
    by_cases same : r.send.una = r.send.iss
    · simp [same]
    · have advances : r.send.iss.val < r.send.una.val := by
        have different : r.send.una.val ≠ r.send.iss.val := fun eq =>
          same (UScalar.eq_of_val_eq eq)
        omega
      simp [same, advances]
  have waiting : decide (r.send.una = r.send.iss) =
      (awaitingSynAck inc.agreed (proj (entries inc.log)) ||
        (deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn)) := by
    rw [← awaiting]
    cases origin : (deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn)
    · simp
    · simp [originSyn origin]
  have short : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).shortSyn = true ∨
      (awaitingSynAck inc.agreed (proj (entries inc.log)) ||
        (deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn)) = false ∨
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto < 3000 := by
    by_cases isSyn : r.send.una = r.send.iss
    · rcases TcpLayerTopTimersTickRto.rtoAfter_short_syn_condition tcpEndpointConfig.rto inc.agreed
        (entries inc.log) (by decide) samples (deferredSyn isSyn) with shortSyn | notWaiting | below
      · exact Or.inl shortSyn
      · rw [← awaiting] at notWaiting
        simp [isSyn] at notWaiting
      · exact Or.inr (Or.inr below)
    · refine Or.inr (Or.inl ?_)
      rw [← waiting]
      simp [isSyn]
  exact TcpLayerTopTimersTickRto.rtt_expire_preserves_rto_sync inc.agreed (entries inc.log)
    t r.rtt row.rtt (decide (r.send.una = r.send.iss)) outstanding waiting
    (hrm.rto_sync four).1 (hrm.rto_sync four).2 deadline syn short

/-- The timeout clears pacing and records a congestion signal on an
ECN-marked connection when the window is open. -/
theorem ecn_sync_backoff {row : conn.Conn Bf Rn}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (state : Part.state.Same r row) (agreed : Part.agreed.Same r row)
    (echo : row.ecn.ece_owed = r.ecn.ece_owed)
    (keepsCwr : r.ecn.cwr_owed = true → row.ecn.cwr_owed = true)
    (zeroWindow : TcpLayerTopTimersTickRtoShape.rtoProbe r = true → row.ecn.cwr_owed = r.ecn.cwr_owed)
    (openWindow : TcpLayerTopTimersTickRtoShape.rtoProbe r = false → r.agreed.ecn = .On → row.ecn.cwr_owed = true)
    (_hold : row.ecn.timer_hold = false)
    (reduced : row.ecn.reduced_until = r.send.max)
    (maxKept : row.send.max = r.send.max) (issKept : row.send.iss = r.send.iss)
    (cover : max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) ≤
      row.ecn.reduced_until.val)
    (t : Nat) (cong : Option CongestionVars) (na rep : Bool) :
    let cr := !TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto
    Fld.ecn_sync.holds lwB lwE l nm row
      (Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry)) := by
  dsimp only
  set cr := !TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto
  set es : List (Entry Msg) := rtoBackoffEntries t cong cr na rep with esDef
  have hentries : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hproto : (Inc.appendOwn inc (es.map Ev.entry)).proto = cwOpt cr t inc.proto := by
    change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
    rw [hentries]
    exact proj_backoff (entries inc.log) t cong cr na rep
  have sameState : row.state = r.state := state
  have sameAgreed : row.agreed = r.agreed := agreed
  simp only [Fld.holds, appendOwn_agreed, hentries, hproto, ectEver_cw, ecnMayMark_cw,
    ecnRequired_cw, peerSyn_cw, eceOn_cw, sameState, sameAgreed, echo]
  intro four
  obtain ⟨seen, marks, required, owed, pending, request, _, _, _, ruOld, _⟩ := hrm.ecn_sync four
  have ruNew : row.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row.send := by
    rw [TcpLayerTier1.ecnReductionCeiling_congr issKept maxKept, reduced]
    exact Nat.le_max_left _ _
  refine ⟨seen, marks, required, owed, ?_, ?_, ?_, ?_,
    TcpLayerTopInv.reductionWindow_at_sent
      ((TcpLayerTopTimersTickRtoRmiLog.lastReductionOffset_backoff _ _ _ _ _ _ _).trans
        (congrArg some (TcpLayerTopTimersTickRtoRmiLog.sentNew_backoff _ _ _ _ _ _ _).symm)) ruNew
      cover⟩
  · intro after
    cases sent : cr with
    | false =>
      rw [sent, cwrPending_cw_false] at after
      exact keepsCwr (pending after)
    | true =>
      have h : (!TcpLayerTopTimersTickRtoShape.rtoProbe r) = true ∧ ectEver inc.proto = true := by
        simpa only [cr, Bool.and_eq_true] using sent
      exact openWindow (by simpa using h.1) (seen h.2)
  · intro after marked
    cases sent : cr with
    | false =>
      have zero : TcpLayerTopTimersTickRtoShape.rtoProbe r = true := by
        cases h : TcpLayerTopTimersTickRtoShape.rtoProbe r <;> simp [cr, h, marked] at sent ⊢
      rw [zeroWindow zero] at after
      rw [cwrPending_cw_false]
      exact request after marked
    | true =>
      exact cwrPending_cr _ _ _
  · exact fun _ => reducedThisWindow_backoff _ _ _ _ _ _ _
  · intro _ i x more received _ _ _ _ _ _ _ noExpiry
    have old : i < (entries inc.log).length := by
      by_contra after
      have found : es[i - (entries inc.log).length]? = some (.received x more) := by
        simpa only [List.getElem?_append_right (Nat.le_of_not_gt after)] using received
      exact (backoff_nonTxRx (List.mem_of_getElem? found)).2.1 x more rfl
    have expiryInLog : (entries inc.log).length < (entries inc.log ++ es).length := by
      rw [esDef, rtoBackoffEntries_eq]
      simp
    have expiry : (entries inc.log ++ es)[(entries inc.log).length]? =
        some (.timerExpired t) := by
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, esDef, rtoBackoffEntries_eq]
      rfl
    have missing := noExpiry _ old expiryInLog _ expiry
    cases missing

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

/-- A timeout keeps the current stall and either carries its earlier delivery
report or appends the report when the threshold has been reached. -/
theorem retrans_sync_backoff {row : conn.Conn Bf Rn} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (bounds : HasFourTuple r.state → RowBounds r)
    (unchanged : ∀ p, p ∉ TcpLayerTopTimersTickRtoShape.backoffChangedParts → p.Same r row)
    (notTimeWait : r.state ≠ .TimeWait)
    (r2Syn : r.retrans.r2_syn_ms = 180000#u64)
    (count : (rtoExpiryCount r).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat r.send.una.val)) U8.max)
    (synProbe : SynNoProbeAnswered r inc)
    (unaSince : row.retrans.una_since = r.retrans.una_since)
    (probeSince : row.retrans.probe_since = r.retrans.probe_since)
    (advice : row.retrans.r1_advised = true ↔
      r.retrans.r1_advised = true ∨ TcpLayerTopTimersTickRtoShape.RtoR1Due r now)
    (c' : congestion.Congestion) :
    Fld.retrans_sync.holds lwB lwE l nm row
      (Inc.appendOwn inc ((rtoEntries inc r c' now).map Ev.entry)) := by
  let t := now.val
  let cong := rtoCong inc r c'
  let cr := !TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto
  let na := rtoR1Hit r now
  let rep := rtoR1Report r now
  change Fld.retrans_sync.holds lwB lwE l nm row
    (Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry))
  have sameState : row.state = r.state := unchanged .state (by decide)
  have sameUna : row.send.una = r.send.una := unchanged .sendUna (by decide)
  have sameMax : row.send.max = r.send.max := unchanged .sendMax (by decide)
  have sameIdle : row.idle = r.idle := unchanged .idle (by decide)
  have sameWhen : row.outstanding_since = r.outstanding_since := unchanged .outstandingSince (by decide)
  have sameWindow : row.send.window = r.send.window := unchanged .sendWindow (by decide)
  set es : List (Entry Msg) := rtoBackoffEntries t cong cr na rep
  have hentries : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  simp only [Fld.holds, appendOwn_agreed, hentries, sameState, sameUna, sameMax, sameIdle,
    sameWhen, sameWindow, unaSince, probeSince]
  intro four outstanding
  obtain ⟨issUna, _, flight⟩ := bounds four
  obtain ⟨iss, una, sentMax, _⟩ := hrm.snd_sync four (by omega)
  set y := UInt32.ofNat r.send.una.val
  have out : TcpProtoSpec.outstanding (sndState inc.agreed (proj (entries inc.log))) y = true := by
    change TcpProtoSpec.outstanding (sndState inc.agreed inc.proto) y = true
    exact outstanding_una_of _ _ _ (by rw [iss]; rfl) una sentMax outstanding flight
  obtain ⟨oldStall, oldWhen, oldProbe, oldReport⟩ := hrm.retrans_sync four outstanding
  obtain ⟨_, stall, _, _⟩ := stall_append tcpEndpointConfig inc.agreed y t es (entries inc.log)
    (fun _ mem => stallQuiet_of_backoff mem) out
  have probes := TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet inc.agreed y es
    (entries inc.log) (fun _ mem => stallQuiet_of_backoff mem) out
  refine ⟨stall.trans oldStall, oldWhen,
    fun zero => probes.trans (oldProbe zero), ?_⟩
  intro advised enabled
  have reportsKept : reportsOn tcpEndpointConfig (entries inc.log ++ es) =
      reportsOn tcpEndpointConfig (entries inc.log) := by
    simp only [es, reportsOn, settingsNow, Settings.read, lastCall_backoff]
  rw [reportsKept] at enabled
  by_cases earlier : r.retrans.r1_advised = true
  · obtain ⟨k, time, same, reached, atReport⟩ := oldReport earlier enabled
    have hkl : k < (entries inc.log).length := same.elim (·.1) (·.1)
    have calm : TcpLayerTopRowRecovery.Calm inc.agreed (entries inc.log) es := by
      show TcpLayerTopRowRecovery.Calm _ _ (rtoBackoffEntries t cong cr na rep)
      rw [TcpLayerTopRowRecovery.backoff_shape]
      exact TcpLayerTopRowRecovery.Calm.timer (TcpLayerTopRowRecovery.backoffTail_quiet t cong cr na rep)
    exact ⟨k, time, TcpLayerTopRowRecovery.sameR1Stall_append_calm calm same,
      by rwa [List.take_append_of_le_length (Nat.le_of_lt hkl)],
      by rwa [List.getElem?_append_left hkl]⟩
  · have due := (advice.mp advised).resolve_left earlier
    have r1Hit : rtoR1Hit r now = true := (rtoR1Hit_iff r now).mpr due
    have switch := hrm.settings_sync.2.2.2.2.2.2.1
    rw [enabled] at switch
    have on : r.settings.reports = .On := by
      cases h : r.settings.reports <;> simp [h] at switch ⊢
    have appended : rep = true := by
      simp [rep, rtoR1Report, r1Hit, earlier, on]
    have esDef : es = rtoBackoffEntries t cong cr na true := by
      simp [es, appended]
    rw [esDef]
    have hit := (rto_r1_cond hrm four notTimeWait issUna outstanding flight r2Syn count synProbe
      r1Hit).2.1
    obtain ⟨k, same, reached, atReport⟩ := report_stall_after_expiry tcpEndpointConfig
      inc.agreed (entries inc.log) y t cong cr na out hit
    exact ⟨k, t, Or.inl same, reached, atReport⟩

/-- FlightSize (RFC 5681 §2) of the protocol log is SND.MAX - SND.UNA of the row. -/
theorem flightSize_of_row (hrm : RowMatchesInc lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826) :
    flightSize inc.agreed inc.proto = r.send.max.val - r.send.una.val := by
  obtain ⟨h1, h2, h3, _⟩ := hrm.snd_sync hft (by omega)
  unfold flightSize
  dsimp only
  rw [h1, h2, h3]
  simp only [Option.isSome_some, ↓reduceIte, UInt32.toNat_sub, UInt32.toNat_ofNat', Nat.reducePow]
  omega

/-- The expiry log's timer observer enters the same recovery phase as the
runtime row. The zero-window path remains outside timeout recovery. -/
theorem timer_resent_active_backoff {row : conn.Conn Bf Rn}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (four : HasFourTuple r.state) (noTimeWait : r.state ≠ .TimeWait)
    (issUna : r.send.iss.val ≤ r.send.una.val) (outstanding : r.send.una.val < r.send.max.val)
    (flight : r.send.max.val - r.send.una.val ≤ 1073741826)
    (congestion : CongestionBackoff r row.congestion) (clk : U64) (pos : UInt32) :
    (timerResentPosition inc.agreed
      (entries inc.log ++ rtoEntries inc r row.congestion clk) pos).1 =
      (match row.congestion.recovery with | .Timeout => true | _ => false) := by
  unfold rtoEntries
  rw [timerResentActive_backoff]
  change ((earliestOutstanding inc.agreed inc.proto).isSome &&
    !zeroWindowRegime inc.agreed inc.proto) = _
  have first := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm four issUna
    (Nat.le_of_lt outstanding) flight
  have synAcked := synAcked_false_iff hrm four issUna outstanding
  have phase := congestion.2.2.2.1
  change row.congestion.recovery = (if rtoZwp r then .None else .Timeout) at phase
  rw [first, ite_eq_left outstanding, phase]
  by_cases syn : r.send.una = r.send.iss
  · simp [zeroWindowRegime, synAcked.mpr syn, rtoZwp, rtoSyn, syn]
  · have acked : (sndState inc.agreed inc.proto).synAcked = true := by
      cases word : (sndState inc.agreed inc.proto).synAcked
      · exact absurd (synAcked.mp word) syn
      · rfl
    have hasWindow := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed inc.proto acked
    cases window : (sndState inc.agreed inc.proto).wnd with
    | none => rw [window] at hasWindow; cases hasWindow
    | some w =>
      have size := ((hrm.snd_sync four (by omega)).2.2.2.2.2.1 noTimeWait
        w.1 w.2.1 w.2.2 window).2.2
      unfold zeroWindowRegime adoptedZero effectiveWindow
      dsimp only
      rw [window]
      simp only [Option.map_some, Option.any_some, Option.isSome_some,
        Bool.true_and, acked, Bool.not_true, Bool.false_or, size]
      by_cases zero : r.send.window = 0#u64
      · simp [rtoZwp, rtoSyn, syn, zero]
      · have positive : r.send.window.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
        simp [rtoZwp, rtoSyn, syn, zero, positive]

#print axioms timer_resent_active_backoff

/-- The per-position relation supplies the repeated-timeout test whenever
there is outstanding sequence space. -/
theorem resent_by_timer_of_range (hrm : RowMatchesInc lwB lwE l nm r inc)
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
theorem outstanding_pos_of_row (hrm : RowMatchesInc lwB lwE l nm r inc)
    (four : HasFourTuple r.state) (issUna : r.send.iss.val ≤ r.send.una.val)
    (flight : r.send.max.val - r.send.una.val ≤ 1073741826)
    {pos : Nat} (start : r.send.una.val ≤ pos) (finish : pos < r.send.max.val) :
    TcpProtoSpec.outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat pos) = true := by
  obtain ⟨iss, una, maxSent, _⟩ := hrm.snd_sync four (by omega)
  unfold TcpProtoSpec.outstanding
  rw [iss, una, maxSent]
  simp only [Option.isSome_some, Bool.true_and]
  rw [TcpLayerTopDataProcPos.inRange32_iff_nat, TcpLayerTopDataProcPos.ofNat32_sub_toNat start (by omega),
    TcpLayerTopDataProcPos.ofNat32_sub_toNat (by omega) (by omega)]
  omega

/-- An ACK can only narrow the tracked interval. The retained positions
keep the same recorded timer resends on the actual receive extension. -/
theorem timer_resent_range_received {row : conn.Conn Bf Rn} {l' : List (CallsEv Msg)}
    {after : Inc Msg} (rx : Rx) (more : RecvMore)
    (prior : TimerResentRange r inc)
    (una : r.send.una.val ≤ row.send.una.val) (maxSent : row.send.max = r.send.max)
    (frontier : row.send_cold.timer_resent_end = r.send_cold.timer_resent_end)
    (log : entries after.log = entries inc.log ++ [.received rx more])
    (settings : after.agreed = inc.agreed)
    (four : HasFourTuple row.state) (issUna : row.send.iss.val ≤ row.send.una.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (matched : RowMatchesInc lwB lwE l' nm row after) : TimerResentRange row after := by
  have afterProto : after.proto = inc.proto ++ [.received rx] := by
    change proj (entries after.log) = _
    rw [log, TcpLayerTopDataRfcRx.proj_snoc_received]
    rfl
  intro pos start finish
  have remaining := outstanding_pos_of_row matched four issUna flight start finish
  rw [settings, afterProto] at remaining
  change (timerResentPosition after.agreed (entries after.log) (UInt32.ofNat pos)).2 = _
  rw [settings, log, TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
  simp only [show proj (entries inc.log) = inc.proto from rfl, remaining, Bool.and_true, frontier]
  exact prior pos (una.trans start) (by rw [maxSent] at finish; exact finish)

/-- The emitted sequence and length determine retransmission coverage
on the lifted outstanding interval, including across a wire wrap. -/
theorem retransmits_of_plan (hrm : RowMatchesInc lwB lwE l nm r inc)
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
  unfold retransmits occupies
  rw [outstanding_pos_of_row hrm four issUna flight start finish, stream, wireSeq, wireLen]
  simp only [Bool.true_and, Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  rw [TcpLayerTopDataProcPos.inRange32_iff_nat, decide_eq_true_eq]
  by_cases ordered : seqNo ≤ pos
  · rw [TcpLayerTopDataProcPos.ofNat32_sub_toNat ordered (by omega)]
    omega
  · have reversed := TcpLayerTopDataProcPos.le32_ofNat_false
      (a := seqNo) (b := pos) (by omega) (by omega)
    rw [TcpLayerArrive.le32_nat, decide_eq_false_iff_not] at reversed
    rw [UInt32.toNat_sub]
    have beforeRing := (UInt32.ofNat seqNo).toNat_lt
    omega

#print axioms retransmits_of_plan

/-- At an old outstanding position, the actual emission frontier and the
protocol append agree when a timer resend starts at the tracked interval. -/
theorem timer_resent_position_sent (a : Agreed) (tr : List (Entry Msg))
    (x : Tx) (more : SendMore) (cold : conn.SendCold) (una iss seqNo prevMax endSeq window : U64)
    (synFlags : U8) (inTimeout : Bool) (pos : Nat)
    (afterEnd : Nat)
    (emitted : afterEnd = TcpLayerTopTimersEmitSent.timerResentEndAfter cold
      una iss seqNo prevMax endSeq window synFlags inTimeout)
    (start : una.val ≤ pos) (finish : pos < prevMax.val)
    (old : (timerResentPosition a tr (UInt32.ofNat pos)).2 =
      decide (pos < cold.timer_resent_end.val))
    (active : (timerResentPosition a tr (UInt32.ofNat pos)).1 = inTimeout)
    (cover : retransmits a (proj tr) x.seg (UInt32.ofNat pos) =
      decide (seqNo.val ≤ pos ∧ pos < endSeq.val))
    (permitted : (!zeroWindowRegime a (proj tr) || x.seg.header.flags.syn) =
      decide (0 < window.val ∨ synFlags ≠ 0#u8 ∨ una = iss))
    (adjacent : inTimeout = true → 0 < window.val ∨ synFlags ≠ 0#u8 ∨ una = iss →
      seqNo.val ≤ pos → pos < endSeq.val → seqNo.val ≤ max una.val cold.timer_resent_end.val) :
    (timerResentPosition a (tr ++ [.sent x more]) (UInt32.ofNat pos)).2 =
      decide (pos < afterEnd) := by
  have next := TcpLayerTopTimersEmitSent.timerResentEndAfter_covers cold una iss seqNo prevMax endSeq
    window synFlags inTimeout pos start finish
  rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_sent]
  dsimp only
  rw [active, old, cover, permitted, emitted]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [next]
  constructor
  · rintro (kept | ⟨⟨on, leftEdge, rightEdge⟩, allow⟩)
    · exact Or.inl kept
    · exact Or.inr ⟨on, by omega, by omega, allow, adjacent on allow leftEdge rightEdge, leftEdge, rightEdge⟩
  · rintro (kept | ⟨on, _, _, allow, _, leftEdge, rightEdge⟩)
    · exact Or.inl kept
    · exact Or.inr ⟨⟨on, leftEdge, rightEdge⟩, allow⟩

/-- The emitted prefix and the new outstanding interval preserve the
resend relation for both retransmitted and newly sent positions. -/
theorem timer_resent_range_sent {row : conn.Conn Bf Rn} {after : Inc Msg}
    {net : Network} {cfg : LocalConfig}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (four : HasFourTuple r.state) (issUna : r.send.iss.val ≤ r.send.una.val)
    (unaMax : r.send.una.val ≤ r.send.max.val)
    (span : row.send.max.val - r.send.una.val ≤ 1073741826)
    (prior : TimerResentRange r inc)
    (frontier : r.send_cold.timer_resent_end.val ≤ r.send.max.val)
    (shape : ShapeOk (entries inc.log))
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (x : Tx) (more : SendMore) (seqNo endSeq : U64) (synFlags : U8) (inTimeout : Bool)
    (sameUna : row.send.una = r.send.una)
    (afterLog : entries after.log = entries inc.log ++ [.sent x more])
    (settings : after.agreed = inc.agreed)
    (emitted : row.send_cold.timer_resent_end.val =
      TcpLayerTopTimersEmitSent.timerResentEndAfter r.send_cold r.send.una r.send.iss
        seqNo r.send.max endSeq r.send.window synFlags inTimeout)
    (active : (timerResentPosition inc.agreed (entries inc.log) 0).1 = inTimeout)
    (cover : ∀ pos, r.send.una.val ≤ pos → pos < r.send.max.val →
      retransmits inc.agreed inc.proto x.seg (UInt32.ofNat pos) =
        decide (seqNo.val ≤ pos ∧ pos < endSeq.val))
    (permitted : (!zeroWindowRegime inc.agreed inc.proto ||
      x.seg.header.flags.syn) = decide (0 < r.send.window.val ∨ synFlags ≠ 0#u8 ∨ r.send.una = r.send.iss))
    (adjacent : inTimeout = true → 0 < r.send.window.val ∨ synFlags ≠ 0#u8 ∨ r.send.una = r.send.iss →
      seqNo.val < r.send.max.val → seqNo.val < endSeq.val →
      seqNo.val ≤ max r.send.una.val r.send_cold.timer_resent_end.val) :
    TimerResentRange row after := by
  intro pos start finish
  rw [sameUna] at start
  rw [settings, afterLog]
  by_cases wasOutstanding : pos < r.send.max.val
  · exact timer_resent_position_sent inc.agreed (entries inc.log) x more r.send_cold
      r.send.una r.send.iss seqNo r.send.max endSeq r.send.window synFlags inTimeout pos
      row.send_cold.timer_resent_end.val emitted start wasOutstanding
      (prior pos start wasOutstanding)
      ((TcpLayerTopDataProcRetransObs.timerResentPosition_active_independent
        inc.agreed (entries inc.log) (UInt32.ofNat pos) 0).trans active)
      (cover pos start wasOutstanding) permitted
      (fun on permitted left right => adjacent on permitted (by omega) (by omega))
  · have notOutstanding : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat pos) = false := by
      by_cases sentSyn : r.send.iss.val < r.send.max.val
      · obtain ⟨iss, una, sentMax, _⟩ := hrm.snd_sync four sentSyn
        unfold outstanding
        rw [iss, una, sentMax]
        simp only [Option.isSome_some, Bool.true_and, Bool.eq_false_iff]
        intro covered
        rw [TcpLayerTopDataProcPos.inRange32_iff_nat,
          TcpLayerTopDataProcPos.ofNat32_sub_toNat start (by omega),
          TcpLayerTopDataProcPos.ofNat32_sub_toNat unaMax (by omega)] at covered
        omega
      · have none := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
          (hrm.unsent_syn_no_syns four (by omega)).1
        simp [outstanding, none]
    rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_sent_unmarked_of_new_position
      inc.agreed (entries inc.log) shape events x more (UInt32.ofNat pos) notOutstanding]
    have endBound : row.send_cold.timer_resent_end.val ≤ r.send.max.val := by
      rw [emitted]
      unfold TcpLayerTopTimersEmitSent.timerResentEndAfter
      split <;> omega
    exact (decide_eq_false (by omega)).symm

#print axioms timer_resent_range_sent

/-- **The congestion entry of an RTO backoff** meets the congestion rules: cwnd is one
SMSS, ssthresh is held on a repeated timeout and is the loss threshold otherwise. -/
theorem rto_cong_cond {net : Network} {now : U64} (c' : congestion.Congestion)
    (hrm : RowMatchesInc lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hest : established inc.agreed inc.proto = true)
    (hcw : c'.cwnd = r.congestion.mss) (hmss : c'.mss = r.congestion.mss)
    (hss : c'.ssthresh.val = (if r.send.una < r.send_cold.timer_resent_end then r.congestion.ssthresh.val
      else lossThresholdFor (cubicOn (entries inc.log)) (r.send.max.val - r.send.una.val)
        r.congestion.mss.val))
    (hresent : ResentByTimerSync r inc) :
    TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log ++ [.timerExpired now.val])
      now.val (.congestion ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩) := by
  obtain ⟨⟨pc, hpc, _, hpcs, _⟩, _, hmssle, _⟩ := hrm.cong_sync hft hest
  have hcn : congestionNow (entries inc.log ++ [.timerExpired now.val]) =
      congestionNow (entries inc.log) :=
    TcpLayerTopTimersTickRtoRmiLog.congestionNow_backoff (entries inc.log) now.val none false
      false false
  have hproj : proj (entries inc.log ++ [Entry.timerExpired now.val]) = inc.proto :=
    TcpLayerTopTimersTickRfc.proj_snoc_timerExpired _ _
  have heo := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm hft hiss
    (Nat.le_of_lt (show r.incarnation.send.una.val < r.incarnation.send.max.val from hlt)) hdiff
  simp only [hlt, ↓reduceIte] at heo
  refine ⟨?_, ?_, ?_⟩
  · rw [hcn, hpc]
    apply timeout_step_ok
    · change earliestOutstanding inc.agreed inc.proto ≠ none
      rw [heo]; simp
    · show c'.cwnd.val ≤ c'.mss.val
      rw [hcw, hmss]
    · change (if resentByTimer inc.agreed (entries inc.log) = true then c'.ssthresh.val = pc.ssthresh
        else c'.ssthresh.val ≤ lossThresholdFor (cubicOn (entries inc.log))
          (flightSize inc.agreed inc.proto) c'.mss.val)
      rw [hresent hest, flightSize_of_row hrm hft hiss hlt hdiff, hmss]
      by_cases resent : r.send.una < r.send_cold.timer_resent_end <;>
        simp [resent] at hss ⊢ <;> omega
  · show c'.mss.val ≤ sendMssNow net.version inc.agreed (proj (entries inc.log ++ [.timerExpired now.val]))
    rw [hproj]
    have hps : (peerSyn inc.proto).isSome = true := by
      unfold established at hest
      simp only [Bool.and_eq_true] at hest
      exact hest.1
    unfold sendMssNow
    rw [hps, hmss]
    simp only [↓reduceIte]
    omega
  · intro pc0 _
    show c'.cwnd.val ≤ pc0.cwnd + c'.mss.val
    rw [hcw, hmss]
    omega

/-- **The CWR reduction after the expiry** keeps the protocol log valid. -/
theorem rto_cwnd_valid {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm r inc) (hft : HasFourTuple r.state)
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

/-- The congestion record after the expiry meets the congestion rules and keeps
SMSS within the current path's cap and at the previous record's SMSS. -/
theorem rto_cong_record {lcfg : LocalConfig} {net : Network} {now : U64}
    (c' : congestion.Congestion)
    (hrm : RowMatchesInc lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hest : established inc.agreed inc.proto = true)
    (hcw : c'.cwnd = r.congestion.mss) (hmss : c'.mss = r.congestion.mss)
    (hss : c'.ssthresh.val = (if r.send.una < r.send_cold.timer_resent_end then r.congestion.ssthresh.val
      else lossThresholdFor (cubicOn (entries inc.log)) (r.send.max.val - r.send.una.val)
        r.congestion.mss.val))
    (hresent : ResentByTimerSync r inc)
    (hcap : r.congestion.mss.val ≤ smssCap lcfg net inc.agreed (entries inc.log)) :
    TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log ++ [.timerExpired now.val])
      now.val (.congestion ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩) ∧
    CongestionRecordOk lcfg net inc.agreed (entries inc.log ++ [.timerExpired now.val])
      ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩ := by
  have cond : TimerAuxCond net tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) now.val
      (.congestion ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩) :=
    rto_cong_cond c' hrm hft hiss hlt hdiff hest hcw hmss hss hresent
  have step : CongestionStepOk inc.agreed (entries inc.log ++ [.timerExpired now.val])
      (congestionNow (entries inc.log ++ [.timerExpired now.val]))
      ⟨c'.cwnd.val, c'.ssthresh.val, c'.mss.val⟩ := cond.1
  have capped : c'.mss.val ≤ smssCap lcfg net inc.agreed (entries inc.log ++ [.timerExpired now.val]) := by
    rw [TcpLayerTopTimersAuxRfc.smssCap_snoc_timerExpired, hmss]
    exact hcap
  refine ⟨cond, step, capped, ?_⟩
  · intro pc hpc
    left
    obtain ⟨⟨pc0, hpc0, _, _, hpcs⟩, _⟩ := hrm.cong_sync hft hest
    have hcn : congestionNow (entries inc.log ++ [.timerExpired now.val]) =
        congestionNow (entries inc.log) :=
      TcpLayerTopTimersTickRtoRmiLog.congestionNow_backoff (entries inc.log) now.val none false
        false false
    rw [hcn, hpc0] at hpc
    have same := Option.some.inj hpc
    subst same
    show c'.mss.val ≤ _
    rw [hpcs, hmss]

/-- The R1 report after the expiry: the earliest RTO position reached its
counted R1 threshold and no zero-window probe was answered. -/
theorem rto_r1_record {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hntw : r.state ≠ .TimeWait)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hr2s : r.retrans.r2_syn_ms = 180000#u64)
    (hcount : (rtoExpiryCount r).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat r.send.una.val)) U8.max)
    (hsyn_no_pa : SynNoProbeAnswered r inc)
    (hhit : rtoR1Hit r now = true) :
    ∃ y n, earliestRtoPosition inc.agreed (entries inc.log) = some y ∧
      (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).1 = .timeouts n ∧
      n ≤ retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val]) y ∧
      probesAnswered inc.agreed (proj (entries inc.log)) = false := by
  obtain ⟨heo, _, hpa⟩ := rto_r1_cond hrm hft hntw hiss hlt hdiff hr2s hcount hsyn_no_pa hhit
  obtain ⟨_, counted, _⟩ := (rtoR1Hit_iff r now).mp hhit
  have hsa := synAcked_false_iff hrm hft hiss hlt
  have threshold := TcpLayerTopTimersRtoRfc.thresholds_of_row hrm hft hiss hlt hr2s hsa
  dsimp only at threshold
  refine ⟨UInt32.ofNat r.send.una.val, 3, by simp [earliestRtoPosition, heo],
    by rw [threshold], ?_, hpa⟩
  have native : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS]; rfl
  rw [native, hcount] at counted
  exact le_trans counted (Nat.min_le_left _ _)

/-- **The connection log with an RTO backoff** is correct for its pair and owes
nothing. -/
theorem rto_backoff_ok {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {now : U64} (c' : congestion.Congestion)
    (hrm : RowMatchesInc lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hntw : r.state ≠ .TimeWait)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hr2s : r.retrans.r2_syn_ms = 180000#u64)
    (hcount : (rtoExpiryCount r).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat r.send.una.val)) U8.max)
    (logicalClock : rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val) =
      (if rtoSince r = seq.FAR then none else some (rtoSince r).val))
    (hcap : established inc.agreed inc.proto = true → ∀ net, network inc.pair = some net →
      r.congestion.mss.val ≤ smssCap (cfgOf secret) net inc.agreed (entries inc.log))
    (hret : r.timers.retransmit.val ≤ now.val)
    (finite : r.timers.retransmit ≠ seq.FAR)
    (hut : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hsyn_no_pa : SynNoProbeAnswered r inc)
    (hresent : ResentByTimerSync r inc)
    (hnr2 : ¬ RtoR2Hit r now)
    (hcong : TcpLayerTopTimersTickRtoShape.rtoProbe r = false → established inc.agreed inc.proto = true →
      c'.cwnd = r.congestion.mss ∧ c'.mss = r.congestion.mss ∧
      c'.ssthresh.val = (if r.send.una < r.send_cold.timer_resent_end then r.congestion.ssthresh.val
        else lossThresholdFor (cubicOn (entries inc.log)) (r.send.max.val - r.send.una.val)
          r.congestion.mss.val))
    (hok : inc.Ok cfgOf secret 0 tcpEndpointConfig)
    (ht : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ now.val) :
    (extendMany inc ((rtoEntries inc r c' now).map Ev.entry)).Ok cfgOf secret 0 tcpEndpointConfig ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ rtoEntries inc r c' now) inc.start.isReopened := by
  obtain ⟨net, hnet, hown, htr⟩ := hok
  have htt := TcpLayerTopTimersTickEcnRfc.entries_time_le ht
  obtain ⟨h1, h2, _⟩ := TcpLayerTopTimersRtoRfc.rto_backoff_burst_rfc cfgOf secret net 0
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened now.val (rtoCong inc r c')
    (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r now) (rtoR1Report r now) htr hrm.no_pending_obl
    htt
    (fun _ => rto_cwnd_valid hrm hft hntw htr.2.2.2.2.1
      (TcpLayerTopTimersTickShared.proto_time_le_of_ev_time_le ht))
    (rto_te_cond hrm hft hntw hiss hlt hdiff hr2s hcount logicalClock hret finite hut
      hnr2)
    (fun c hc => by
      unfold rtoCong at hc
      split at hc
      · rename_i hcond
        cases hc
        simp only [Bool.and_eq_true] at hcond
        have hest := hcond.2
        have hz : TcpLayerTopTimersTickRtoShape.rtoProbe r = false := by simpa using hcond.1
        obtain ⟨hcw, hmss, hss⟩ := hcong hz hest
        exact rto_cong_record c' hrm hft hiss hlt hdiff hest hcw hmss hss hresent
          (hcap hest net hnet)
      · cases hc)
    (fun hrep => by
      have hhit : rtoR1Hit r now = true := by
        unfold rtoR1Report at hrep
        simp only [Bool.and_eq_true] at hrep
        exact hrep.1.1
      exact rto_r1_record hrm hft hntw hiss hlt hdiff hr2s hcount hsyn_no_pa hhit)
  refine ⟨⟨net, hnet, ?_, ?_⟩, h2⟩
  · intro e he
    change e ∈ inc.own ++ (rtoEntries inc r c' now).map Ev.entry at he
    rcases List.mem_append.1 he with he | he
    · exact hown e he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff hx with rfl | hk
      · trivial
      · rcases hk with ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial
  · change EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries (extendMany inc ((rtoEntries inc r c' now).map Ev.entry)).log) inc.start.isReopened
    rw [extendMany_log, TcpLayerTopTimersTickRtoRmiLog.entries_append_map]
    exact h1

end

section

open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickSlot

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The actual timeout either retains the old loss window or saves the
episode it ends, with the window's width in the lifted sequence space. -/
private theorem previous_loss_backoff {l : List (CallsEv Msg)} {nm : Nat}
    {r row : conn.Conn Bf Rn} {inc : Inc Msg} {clk : U64}
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r inc)
    (four : HasFourTuple r.state) (establishedBefore : established inc.agreed inc.proto = true)
    (hasSent : r.send.iss.val < r.send.max.val)
    (maxBelow : r.send.max.val < seq.LIMIT.val)
    (flight : r.send.max.val - r.send.una.val ≤ 1073741826)
    (una : row.send.una = r.send.una) (loss : LossWindowBackoff r row)
    (episodeSpan : r.congestion.recovery = .Fast →
      r.send.max.val + max r.send_cold.loss_flight.val 1 - (r.congestion.recover.val + 1) < 2147483648)
    (savedFlight : r.congestion.recovery = .Fast → r.send_cold.loss_flight.val ≤ 1073741821) :
    rowPreviousLoss row (Inc.appendOwn inc ((rtoEntries inc r row.congestion clk).map Ev.entry)) := by
  let es := rtoEntries inc r row.congestion clk
  obtain ⟨_, _, _, _, _, wasFast, wasRecovering, activeEpisode, _, _, _, oldHistory⟩ :=
    hrm.cong_sync four establishedBefore
  have logAfter : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have episodes := lossEpisode_backoff inc.agreed (entries inc.log) clk.val
    (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
  unfold rowPreviousLoss
  rw [appendOwn_agreed, logAfter]
  have previous : (lossEpisode inc.agreed (entries inc.log ++ es)).2 =
      prevAfterTimeout inc.agreed (entries inc.log) := congrArg Prod.snd episodes
  have episodes' : lossEpisode inc.agreed (entries inc.log ++ es) =
      (none, prevAfterTimeout inc.agreed (entries inc.log)) := episodes
  rw [episodes']
  dsimp only
  unfold prevAfterTimeout
  cases oldEpisode : (lossEpisode inc.agreed (entries inc.log)).1 with
  | none =>
    have quiet : r.congestion.recovery ≠ .Fast := by
      intro fast
      rcases wasFast.mp fast with recovering | lossActive
      · have impossible := wasRecovering recovering
        rw [oldEpisode] at impossible
        cases impossible
      · rw [oldEpisode] at lossActive
        cases lossActive
    obtain ⟨start, finish⟩ := loss.2.2 quiet
    have old := oldHistory.1
    unfold rowPreviousLoss at old
    rw [oldEpisode] at old
    rw [start, finish, una]
    exact old
  | some active =>
    have fast : r.congestion.recovery = .Fast :=
      wasFast.mpr (Or.inr (by rw [oldEpisode]; rfl))
    obtain ⟨recover, oldFlight, unaRecover, recoverMax, _⟩ := activeEpisode active oldEpisode
    obtain ⟨start, finish⟩ := loss.2.1 fast
    have window := episodeSpan fast
    have saved := savedFlight fast
    have liftLimit : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
    have farLimit := TcpLayerTopTimersTickRow.seq_FAR_nat
    have startBelow : r.congestion.recover.val + 1 ≤ seq.FAR.val := by omega
    have endBelow : r.send.max.val + max r.send_cold.loss_flight.val 1 ≤ seq.FAR.val := by omega
    rw [Nat.min_eq_left startBelow] at start
    rw [Nat.min_eq_left endBelow] at finish
    have positiveSpan : 1 ≤ max r.send_cold.loss_flight.val 1 := Nat.le_max_right _ _
    have nxt := (hrm.snd_sync four hasSent).2.2.1
    refine ⟨?_, start ▸ recover.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro empty
      rw [empty] at finish
      have zero : (0#u64 : U64).val = 0 := rfl
      omega
    · change UInt32.ofNat row.send_cold.prev_loss_end.val =
        (sndState inc.agreed inc.proto).nxt + UInt32.ofNat (max active.flight 1)
      rw [finish, nxt, oldFlight, UInt32.ofNat_add]
    · omega
    · intro _
      rw [una]
      omega
    · omega
    · rw [una]
      omega
    · rw [una]
      omega

/-- An active row's saved loss flight is read at the actual entry in its
valid log. The ordinary flight bound therefore applies at that earlier prefix. -/
theorem saved_flight_from_log {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r inc)
    (valid : inc.Ok cfgOf secret 0 tcpEndpointConfig)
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

/-- An active timeout cursor inside the old flight cannot run past the
contiguous recorded retransmissions. Once the cursor reaches MAX it may
continue with new data. -/
def TimerResendCursor {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.congestion.recovery = .Timeout →
    row.resend = .No ∧ (row.send.next.val < row.send.max.val →
      row.send.next.val ≤ max row.send.una.val row.send_cold.timer_resent_end.val)

/-- Deferring the chosen row retains its send cursor and resend coverage.
The deferral event leaves the protocol history unchanged. -/
theorem timer_resend_deferred_row {s : Tcp M Bf Rn Rw Ow} {i : Usize}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {l : List (CallsEv Msg)}
    (storage : TcpStorageLaws mem) (now : U64)
    (prepared : s.prepared = Prepared.Row i) (slot : SlotSome mem s i row)
    (cursor : TimerResendCursor row) (range : TimerResentRange row inc) :
    let es : List (CallsEv Msg) :=
      [.deferred (TcpLayerStepClock.effNow s now).val (slotRecordId i row)]
    ∃ after armed,
      output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan
        (TcpLayerStepClock.effNow s now) = ok armed ∧
      (tcpTakes mem).LayerInst.deferred s now = ok after ∧
      SlotSome mem after i (TcpLayerTopTimersChosen.deferRow armed) ∧
      toHostLog (l ++ es) = toHostLog l ∧
      TimerResendCursor (TcpLayerTopTimersChosen.deferRow armed) ∧
      TimerResentRange (TcpLayerTopTimersChosen.deferRow armed) inc := by
  obtain ⟨count, counted, bound, observed⟩ := slot
  obtain ⟨armed, arm, fields⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row s.built.plan (TcpLayerStepClock.effNow s now)
  obtain ⟨_, _, run, countAfter, _, readsAfter⟩ :=
    TcpLayerTopTimersChosen.deferred_chosen_row mem storage.rows s now i row armed count
      prepared counted bound observed arm
  refine ⟨_, armed, arm, run, ⟨count, countAfter, bound, ?_⟩, ?_, ?_⟩
  · simpa using readsAfter i
  · rw [toHostLog_append]; simp [toHostLog]
  · rcases fields with rfl | ⟨_, _, _, _, rfl, _, _⟩
    · exact ⟨cursor, range⟩
    · exact ⟨cursor, range⟩

#print axioms timer_resend_deferred_row

/-- The real backoff places the resend cursor at the first outstanding position. -/
theorem timer_resend_cursor_backoff
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn}
    (slot : SlotInv laws config key cs l clk ro ao i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row) : TimerResendCursor row := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, next,
    _, _, _, _, fields, _, _, unchanged⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have una : row.send.una = r.send.una := unchanged .sendUna (by decide)
  have cursor : row.send.next = row.send.una := by
    rw [una, next]
    split
    · rename_i same
      exact same.symm
    · rfl
  refine fun timeout => ⟨fields.resend_none.resolve_right (fun first => by
    rw [first.2] at timeout; cases timeout), fun _ => ?_⟩
  rw [cursor]
  exact Nat.le_max_left _ _

#print axioms timer_resend_cursor_backoff

/-- An occupying timer resend advances the cursor and its contiguous end
together. An empty segment does not advance either position. -/
theorem timer_resend_cursor_sent {old row : conn.Conn Bf Rn} (seqNo endSeq : U64)
    (synFlags : U8) (prior : TimerResendCursor old)
    (phase : row.congestion.recovery = old.congestion.recovery)
    (resend : old.resend = .No → row.resend = .No)
    (una : row.send.una = old.send.una)
    (next : row.send.next.val =
      if endSeq = seqNo then old.send.next.val else max endSeq.val old.send.next.val)
    (maxSent : row.send.max.val = max endSeq.val old.send.max.val)
    (planBound : seqNo.val ≤ old.send.max.val)
    (endBound : seqNo.val ≤ endSeq.val)
    (sequential : endSeq ≠ seqNo → seqNo = old.send.next)
    (permitted : endSeq ≠ seqNo → endSeq.val < old.send.max.val →
      0 < old.send.window.val ∨ synFlags ≠ 0#u8 ∨ old.send.una = old.send.iss)
    (frontier : old.congestion.recovery = .Timeout →
      row.send_cold.timer_resent_end.val =
        TcpLayerTopTimersEmitSent.timerResentEndAfter old.send_cold old.send.una old.send.iss
          seqNo old.send.max endSeq old.send.window synFlags true) :
    TimerResendCursor row := by
  intro active
  rw [phase] at active
  obtain ⟨noResend, oldCursor⟩ := prior active
  refine ⟨resend noResend, fun within => ?_⟩
  rw [una, frontier active, next]
  by_cases empty : endSeq = seqNo
  · rw [ite_eq_left empty]
    simp only [TcpLayerTopTimersEmitSent.timerResentEndAfter, empty, lt_irrefl,
      and_false, false_and, ite_false]
    have oldMax : row.send.max.val = old.send.max.val := by
      rw [maxSent, empty, Nat.max_eq_right planBound]
    rw [next, ite_eq_left empty, oldMax] at within
    exact oldCursor within
  · have used : seqNo.val < endSeq.val :=
      Nat.lt_of_le_of_ne endBound (fun same => empty (UScalar.eq_of_val_eq same.symm))
    have atNext := congrArg UScalar.val (sequential empty)
    have advanced : row.send.next.val = endSeq.val := by
      rw [next, ite_eq_right empty, ← atNext, Nat.max_eq_left (Nat.le_of_lt used)]
    rw [advanced, maxSent] at within
    have adjacent := oldCursor (show old.send.next.val < old.send.max.val by omega)
    unfold TcpLayerTopTimersEmitSent.timerResentEndAfter
    rw [ite_eq_right empty, ← atNext, Nat.max_eq_left (Nat.le_of_lt used)]
    have record : true = true ∧ seqNo.val < old.send.max.val ∧ seqNo.val < endSeq.val ∧
        (0 < old.send.window.val ∨ synFlags ≠ 0#u8 ∨ old.send.una = old.send.iss) ∧
        seqNo.val ≤ max old.send.una.val old.send_cold.timer_resent_end.val :=
      ⟨rfl, by omega, used, permitted empty (by omega), by omega⟩
    rw [ite_eq_left record, Nat.min_eq_left (by omega)]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

#print axioms timer_resend_cursor_sent

/-- The actual successful send preserves the timeout cursor when its
occupying plan is sequential and can mark a resend or carries the cursor
to the end of the flight with a FIN. -/
theorem timer_resend_cursor_of_sent {old row : conn.Conn Bf Rn}
    {built : output.Built} {now : U64}
    (prior : TimerResendCursor old)
    (sound : ColdMaskSound old)
    (planned : TcpLayerTopTimersBurstSent.PlanFacts old built.plan)
    (planCursor : TcpLayerTopTimersBurstSent.PlanCursor old built.plan)
    (permitted : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
      0 < old.send.window.val ∨ (built.plan.flags &&& arrive.SYN) ≠ 0#u8 ∨
        (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) ≠ 0#u8 ∧
          old.send.max.val ≤ built.plan.seq.val + built.plan.text.val + 1))
    (run : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old built now = ok row) :
    ∃ endSeq, TcpLayerTopTimersBurstSent.SentCursor old built.plan row endSeq ∧
      TimerResendCursor row := by
  obtain ⟨endSeq, cursor, frontier⟩ := TcpLayerTopTimersBurstSent.sent_cursor_timeout
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    now old row built sound run
  have endBound : built.plan.seq.val ≤ endSeq.val := by rw [cursor.end_val]; omega
  refine ⟨endSeq, cursor, ?_⟩
  by_cases timeout : old.congestion.recovery = .Timeout
  · refine timer_resend_cursor_sent built.plan.seq endSeq (built.plan.flags &&& arrive.SYN) prior
      cursor.recovery cursor.resend_no cursor.una cursor.next_val cursor.max_val planned.seq_le_max
      endBound (fun occupied => (planCursor (prior timeout).1 (cursor.end_ne.mp occupied)).1)
      ?_ frontier
    intro occupied interior
    rcases permitted (cursor.end_ne.mp occupied) with window | syn | ⟨fin, reachesEnd⟩
    · exact Or.inl window
    · exact Or.inr (Or.inl syn)
    · simp only [cursor.end_val, bne_iff_ne.mpr fin, ↓reduceIte] at interior
      omega
  · intro afterTimeout
    rw [cursor.recovery] at afterTimeout
    exact (timeout afterTimeout).elim

#print axioms timer_resend_cursor_of_sent

/-- A prepared row that really writes its output returns the chosen row with
the timeout cursor preserved. The refused SEND uses a different call. -/
theorem timer_resend_cursor_of_write_chosen
    {s s' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (prior : TimerResendCursor old) (sound : ColdMaskSound old)
    (planned : TcpLayerTopTimersBurstSent.PlanFacts old s.built.plan)
    (planCursor : TcpLayerTopTimersBurstSent.PlanCursor old s.built.plan)
    (permitted : 0 < s.built.plan.text.val ∨ (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
      0 < old.send.window.val ∨ (s.built.plan.flags &&& arrive.SYN) ≠ 0#u8 ∨
        (((s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) ≠ 0#u8 ∧
          old.send.max.val ≤ s.built.plan.seq.val + s.built.plan.text.val + 1))
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row endSeq, SlotSome mem s' i row ∧
      TcpLayerTopTimersBurstSent.SentCursor old s.built.plan row endSeq ∧ TimerResendCursor row := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, _, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨endSeq, cursor, kept⟩ :=
    timer_resend_cursor_of_sent (old := TcpLayerTopTimersBurst.rowAtClock
      (TcpLayerStepClock.effNow s now) old) prior sound (planned.at_clock _)
      (planCursor.at_clock _) permitted sent
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, endSeq, ⟨count, ?_, bound, ?_⟩, cursor.before_clock, kept⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp

#print axioms timer_resend_cursor_of_write_chosen

/-- Two lifted positions less than 2^31 apart are ordered by `lt32` as numbers. -/
theorem lt32_ofNat_of_lt (a b : Nat) (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

/-- The actual timeout preserves the row match given the previous episode's
sequence-space bound and the congestion avoidance history. -/
theorem row_matches_backoff {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg} {nm : Nat}
    (slot : SlotInv laws config key cs l clk ro ao i r)
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r inc)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row)
    (samples : RttSamplesOk inc.agreed (entries inc.log))
    (valid : inc.Ok cfgOf secret 0 tcpEndpointConfig)
    (loggedByNow : ∀ ev ∈ inc.log, ∀ t, ev.time = some t → t ≤ clk.val)
    (resent : ResentByTimerSync r inc)
    (retry : BackoffRetry (cfgOf secret) inc r clk)
    (episodeSpan : established inc.agreed inc.proto = true → r.congestion.recovery = .Fast →
      r.send.max.val + max r.send_cold.loss_flight.val 1 - (r.congestion.recover.val + 1) < 2147483648)
    (avoidanceHistory : established inc.agreed inc.proto = true →
      let es := rtoEntries inc r row.congestion clk
      rowAvoidanceHistory row (Inc.appendOwn inc (es.map Ev.entry))) :
    let es := rtoEntries inc r row.congestion clk
    let after := Inc.appendOwn inc (es.map Ev.entry)
    after.Ok cfgOf secret 0 tcpEndpointConfig ∧ ResentByTimerSync row after ∧
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es.map (closeEv nm inc.pair)) nm row after ∧
    (RttSpec.Precision.ContainsEstimate (RttProofs.tcp r.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) := by
  dsimp only
  obtain ⟨nativeEstimate, shape⟩ := tick_rto_shape_with_estimate _ _ _ _ slot rfl branch run
  obtain ⟨four, _, _, _, _, _, _, _, _, _, _, _, _, karn, deadline, rto, shortSyn,
    unaSince, probeSince, advice, ackTimer, ackOwed, ackCause, next, alive, ecn, congestionAfter, loss, hostFields, _, _, unchanged⟩ := shape
  obtain ⟨_, _, noIdleClose, due, outstanding, noR2⟩ := branch
  have timeoutRange := slot.slot_wf.user_timeout_ms_ok
  have idleOff := slot.slot_wf.idle_off_iff
  have live := slot.slot_wf.connected
  obtain ⟨_, issUna, unaNext, nextMax, maxBelow, flight, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, unaTime, _, _, _, _, _, _, probeTime, _⟩ := live four
  have bounds : HasFourTuple r.state → RowBounds r := fun _ =>
    ⟨issUna, unaNext.trans nextMax, (span_of_room flight)⟩
  have outstandingInLog : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = true := by
    change (earliestOutstanding inc.agreed inc.proto).isSome = true
    rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm four issUna
      (unaNext.trans nextMax) (span_of_room flight), ite_eq_left outstanding]
    rfl
  have hasSent : r.send.iss.val < r.send.max.val := by omega
  have started : phase inc.agreed inc.proto ≠ .start := by
    rw [hrm.phase_eq]
    cases state : r.state <;> simp [rowPhase, state, hasSent, HasFourTuple] at four ⊢
  let es := rtoEntries inc r row.congestion clk
  have noTimeWait : r.state ≠ .TimeWait := fun tw => by
    have same := hrm.tw_una_max tw
    rw [same] at outstanding
    exact Nat.lt_irrefl _ outstanding
  have noSynProbe : SynNoProbeAnswered r inc := by
    intro syn
    cases answered : probesAnswered inc.agreed inc.proto
    · rfl
    · have present := (((hrm.alive_sync four).2.2.1 noTimeWait).mpr answered).2
      rw [hrm.syn_probe_unanswered four syn] at present
      cases present
  have timeoutNotExpired : userTimeoutExpiredAt inc.agreed (entries inc.log) clk.val = false := by
    by_cases answered : probesAnswered inc.agreed inc.proto = true
    · exact TcpLayerTopTimersUserTimeout.userTimeoutExpiredAt_eq_false_of_probes_answered _ _ _ answered
    refine TcpLayerTopTimersTickRow.userTimeoutExpiredAt_eq_false_of_not_reached clk hrm four
      noTimeWait issUna (unaNext.trans nextMax) (span_of_room flight) idleOff
      (fun on => (slot.idle_deadlines_exact.2.2.2.1 on).2)
      (fun on pending => ((hrm.retrans_sync four pending).2.1 on)) noIdleClose.1 ?_
    intro atFar configured pending sumAtFar
    apply noIdleClose.2
    have farPositive : 0 < seq.FAR.val := by
      rw [TcpLayerTopTimersTickRow.seq_FAR_nat]
      decide
    have limit : r.user_timeout_ms.val < seq.FAR.val := by
      rcases timeoutRange with disabled | ⟨_, bounded⟩
      · exact absurd disabled configured
      · omega
    refine ⟨atFar, limit, four, noTimeWait, ?_, pending, ?_⟩
    · intro ⟨zero, yes, _⟩
      exact answered (((hrm.alive_sync four).2.2.1 noTimeWait).mp ⟨zero, yes⟩)
    · rw [atFar]
      omega
  have values : TcpLayerTopTimersTickRtoShape.rtoProbe r = false → established inc.agreed inc.proto = true →
      row.congestion.cwnd = r.congestion.mss ∧ row.congestion.mss = r.congestion.mss ∧
      row.congestion.ssthresh.val =
        (if r.send.una < r.send_cold.timer_resent_end then r.congestion.ssthresh.val
         else lossThresholdFor (cubicOn (entries inc.log)) (r.send.max.val - r.send.una.val)
           r.congestion.mss.val) := by
    intro openWindow _
    obtain ⟨mss, _, _, _, _, _, sizes⟩ := congestionAfter
    obtain ⟨window, threshold⟩ := sizes openWindow
    exact ⟨window, mss, hrm.settings_sync.2.1.symm ▸ threshold⟩
  have r2Syn := slot.retrans_limits_wf
  have timerFinite : r.timers.retransmit ≠ seq.FAR := by
    intro never
    rw [never] at due
    exact (Nat.lt_irrefl _ due.2)
  obtain ⟨validAfter, obligations⟩ := rto_backoff_ok row.congestion hrm four noTimeWait issUna
    outstanding (span_of_room flight) r2Syn retry.1 retry.2.1 retry.2.2.2.2 due.1 timerFinite
    timeoutNotExpired noSynProbe resent noR2 values valid loggedByNow
  have kept : ∀ o ∈ backoffKept, o.Kept nm l inc
      (l ++ es.map (closeEv nm inc.pair)) (es.map Ev.entry) :=
    backoff_log_kept nm l inc clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk) started obligations
  have oldOnNewLog {f : Fld} (reads : ∀ o ∈ f.logReads, o ∈ backoffKept) :
      f.holds (bufLaw laws) (runsLaw laws) (l ++ es.map (closeEv nm inc.pair))
        nm r (Inc.appendOwn inc (es.map Ev.entry)) :=
    f.log_frame hrm bounds (fun o mem => kept o (reads o mem)) (rowMatchesInc_field hrm f)
  have resentAfter := resentByTimerSync_backoff resent (unchanged .sendUna (by decide)) loss.1
    clk.val (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
    (rtoR1Hit r clk) (rtoR1Report r clk)
  refine ⟨validAfter, resentAfter, ?_, estimate_containment_backoff clk nativeEstimate outstandingInLog⟩
  refine rowMatchesInc_frame hrm bounds backoffChangedParts unchanged backoffKept kept ?_
  frame_rest
  case tw_retransmit_clear =>
    intro timeWait
    rw [unchanged .state (by decide)] at timeWait
    exact (noTimeWait timeWait).elim
  case listen_sync =>
    exact listen_sync_backoff four (unchanged .state (by decide))
  case last_send_rto =>
    -- the expiry doubles the RTO up to its cap and sends nothing
    have ks := kept .syns (by decide)
    have kd := kept .snd (by decide)
    simp only [Obs.Kept, keptOf] at ks kd
    dsimp only [Fld.holds]
    intro _ hest y t0 r0 hout hls
    simp only [appendOwn_agreed] at hest hout
    rw [ks.2.2.2.2.2.2] at hest
    rw [kd.1] at hout
    simp only [appendOwn_agreed, appendOwn_entries, entries_map_entry, rtoEntries,
      lastSend_backoff] at hls
    simp only [appendOwn_agreed, appendOwn_entries, entries_map_entry, rtoEntries,
      rtoAfter_backoff,
      TcpLayerTopTimersTickRto.rtoAfter_snoc_timerExpired _ _ _ _ outstandingInLog]
    have old := hrm.last_send_rto four hest y t0 r0 hout hls
    obtain ⟨lo, hi⟩ := rtoAfter_range inc.agreed (entries inc.log)
    show r0 ≤ min 60000 (2 * (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto)
    exact le_min (le_trans old hi) (by linarith)
  case cong_sync =>
    intro _ establishedAfter
    have logAfter : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
      rw [appendOwn_entries, entries_map_entry]
    have protoAfter : (Inc.appendOwn inc (es.map Ev.entry)).proto =
        cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) clk.val inc.proto := by
      change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
      rw [logAfter]
      exact proj_backoff _ _ _ _ _ _
    have establishedBefore : established inc.agreed inc.proto = true := by
      change established inc.agreed (Inc.appendOwn inc (es.map Ev.entry)).proto = true at establishedAfter
      simpa only [protoAfter, established_cw] using establishedAfter
    obtain ⟨observed, mssLower, mssUpper, _, _, _, _, _, rtoOld, seenAck, lastAck, _⟩ :=
      hrm.cong_sync four establishedBefore
    obtain ⟨smss, dupZero, recoverPoint, recovery, _, probeSizes, _⟩ := congestionAfter
    have noFast : row.congestion.recovery ≠ .Fast := by
      rw [recovery]
      split <;> intro impossible <;> cases impossible
    have agreed : row.agreed = r.agreed := unchanged .agreed (by decide)
    have ends : row.ends = r.ends := unchanged .ends (by decide)
    have una : row.send.una = r.send.una := unchanged .sendUna (by decide)
    have rxWindow : row.has_rx_ack_window = r.has_rx_ack_window ∧
        row.last_rx_ack_window = r.last_rx_ack_window := unchanged .rxAckWindow (by decide)
    have newest := congestionNow_backoff (entries inc.log) clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
    have dups := dupAcks_backoff inc.agreed (entries inc.log) clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
    have recovered := inRecovery_backoff inc.agreed (entries inc.log) clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
    have episodes := lossEpisode_backoff inc.agreed (entries inc.log) clk.val
      (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
    have episode := congrArg Prod.fst episodes
    have savedLoss := previous_loss_backoff (clk := clk) hrm four establishedBefore hasSent maxBelow (span_of_room flight)
      una loss (episodeSpan establishedBefore)
      (fun fast => saved_flight_from_log hrm valid four establishedBefore fast)
    have receives : rxs (Inc.appendOwn inc (es.map Ev.entry)).proto = rxs inc.proto := by
      rw [protoAfter, rxs_cw]
    have repairHistory : rowRepairHistory row (Inc.appendOwn inc (es.map Ev.entry)) :=
      rowRepairHistory_after_timer (entries inc.log)
        (TcpLayerTopTimersTickRtoRmiLog.backoffRest clk.val (rtoCong inc r row.congestion)
          (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)) clk.val
        (by rw [logAfter]; exact congrArg _ (TcpLayerTopTimersTickRtoRmiLog.rtoBackoffEntries_eq _ _ _ _ _))
        (fun e he x m h => by
          subst h
          rcases TcpLayerTopTimersTickRtoRmiLog.restKind_of_mem he with ⟨_, h⟩ | h | h | h <;> cases h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨savedLoss, avoidanceHistory establishedBefore, repairHistory⟩⟩
    · rw [logAfter]
      change ∃ c, congestionNow (entries inc.log ++
        rtoBackoffEntries clk.val (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
          (rtoR1Hit r clk) (rtoR1Report r clk)) = some c ∧ _
      rw [newest]
      cases probe : TcpLayerTopTimersTickRtoShape.rtoProbe r with
      | false =>
        exact ⟨⟨row.congestion.cwnd.val, row.congestion.ssthresh.val, row.congestion.mss.val⟩,
          by simp [rtoCong, probe, establishedBefore], rfl, rfl, rfl⟩
      | true =>
        obtain ⟨window, threshold⟩ := probeSizes probe
        rw [window, threshold, smss]
        simpa [rtoCong, probe] using observed
    · simpa only [agreed, smss] using mssLower
    · rw [agreed, ends, smss, appendOwn_agreed]
      exact mssUpper
    · rw [logAfter, dupZero]
      simp [es, rtoEntries, dups]
    · intro _
      rw [logAfter, dupZero]
      simp [es, rtoEntries, dups]
    · rw [logAfter]
      simp [es, rtoEntries, noFast, recovered, episode]
    · rw [logAfter]
      simp [es, rtoEntries, recovered]
    · rw [logAfter]
      intro ep existsEpisode
      change (lossEpisode inc.agreed (entries inc.log ++ es)).1 = some ep at existsEpisode
      have absent : (lossEpisode inc.agreed (entries inc.log ++ es)).1 = none := episode
      rw [absent] at existsEpisode
      cases existsEpisode
    · refine ⟨fun _ => by rw [una, recoverPoint]; omega, fun rp point => ?_⟩
      -- the timeout raises the recovery point to SND.NXT, where the runtime puts `recover + 1`
      have maxRow : row.send.max = r.send.max := unchanged .sendMax (by decide)
      have nxt := (hrm.snd_sync four hasSent).2.2.1
      rw [logAfter] at point
      change rtoRecoveryPoint inc.agreed (entries inc.log ++ rtoBackoffEntries clk.val
        (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk)
        (rtoR1Report r clk)) = some rp at point
      rw [TcpLayerTopTimersTickRtoRmiLog.rtoRecoveryPoint_backoff] at point
      simp only [outstandingInLog, ↓reduceIte] at point
      change (match rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => some (sndState inc.agreed inc.proto).nxt
        | some rp => some (if lt32 rp (sndState inc.agreed inc.proto).nxt then
            (sndState inc.agreed inc.proto).nxt else rp)) = some rp at point
      rw [nxt] at point
      have recoverMax : row.congestion.recover.val + 1 = r.send.max.val := by
        rw [recoverPoint]; omega
      rw [maxRow, recoverMax]
      refine ⟨?_, Nat.le_refl _⟩
      cases old : rtoRecoveryPoint inc.agreed (entries inc.log) with
      | none =>
        rw [old] at point
        exact (Option.some.inj point).symm
      | some rp0 =>
        rw [old] at point
        obtain ⟨atOld, belowMax⟩ := rtoOld.2 rp0 old
        have unaBelow : r.send.una.val ≤ r.congestion.recover.val + 1 :=
          rtoOld.1 (by rw [old]; simp)
        have pointEq := (Option.some.inj point).symm
        rw [pointEq]
        split
        · rfl
        · rename_i notBelow
          rw [atOld]
          rcases Nat.lt_or_eq_of_le belowMax with lt | eq
          · exfalso
            apply notBelow
            rw [atOld]
            exact lt32_ofNat_of_lt _ _ lt (by omega)
          · rw [eq]
    · rw [rxWindow.1, receives]
      exact seenAck
    · rw [rxWindow.2, receives]
      exact lastAck
  case cubic_sync =>
    intro _ _ active
    obtain ⟨cubic, probe⟩ := hostFields.cubic_probe active
      (fun prior => (hrm.cubic_sync four noTimeWait prior).2.1)
    have zwpTrue : rtoZwp r = true := ((Bool.and_eq_true _ _).mp probe).1
    have oldActive := (congrArg congestion.Cubic.epoch_active cubic).symm.trans active
    obtain ⟨establishedBefore, algorithm, _, sentData, estimate, remainder, count⟩ :=
      hrm.cubic_sync four noTimeWait oldActive
    have sizes := congestionAfter.2.2.2.2.2.1 probe
    have recovery := congestionAfter.2.2.2.1
    change row.congestion.recovery = (if rtoZwp r then .None else .Timeout) at recovery
    rw [zwpTrue] at recovery
    have phase := timer_resent_active_backoff hrm four noTimeWait issUna outstanding (span_of_room flight)
      congestionAfter clk 0
    unfold rtoEntries at phase
    rw [timerResentActive_backoff] at phase
    change ((earliestOutstanding inc.agreed inc.proto).isSome &&
      !zeroWindowRegime inc.agreed inc.proto) =
      (match row.congestion.recovery with | .Timeout => true | _ => false) at phase
    rw [recovery] at phase
    have quiet : ((earliestOutstanding inc.agreed (proj (entries inc.log))).isSome &&
        !zeroWindowRegime inc.agreed (proj (entries inc.log))) = false := phase
    have logAfter : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
      rw [appendOwn_entries, entries_map_entry]
    have bare : es = rtoBackoffEntries clk.val none false (rtoR1Hit r clk) (rtoR1Report r clk) := by
      simp [es, rtoEntries, rtoCong, probe]
    have boundAfter : cubicCaBounds inc.agreed (entries inc.log ++ es) =
        cubicCaBounds inc.agreed (entries inc.log) := by
      rw [bare]
      exact TcpLayerTopTimersTickRtoRmiLog.cubicCaBounds_quiet_backoff _ _ _ _ _ quiet
    have protoAfter : (Inc.appendOwn inc (es.map Ev.entry)).proto = inc.proto := by
      change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = proj (entries inc.log)
      rw [logAfter]
      simpa [es, rtoEntries, probe, cwOpt] using
        (proj_backoff (entries inc.log) clk.val (rtoCong inc r row.congestion)
          (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk))
    have settings : row.settings.algorithm = r.settings.algorithm := unchanged .ccAlgorithm (by decide)
    have iss : row.send.iss = r.send.iss := unchanged .sendIss (by decide)
    have una : row.send.una = r.send.una := unchanged .sendUna (by decide)
    refine ⟨?_, settings.trans algorithm, CongestionBackoff.not_fast congestionAfter, ?_, ?_, ?_, ?_⟩
    · change established (Inc.appendOwn inc (es.map Ev.entry)).agreed
        (Inc.appendOwn inc (es.map Ev.entry)).proto = true
      simpa only [appendOwn_agreed, protoAfter] using establishedBefore
    · simpa only [iss, una] using sentData
    · change row.cc.cubic.w_est.val ≤ max
        (cubicCaBounds (Inc.appendOwn inc (es.map Ev.entry)).agreed
          (entries (Inc.appendOwn inc (es.map Ev.entry)).log)).2 row.congestion.cwnd.val
      simpa only [appendOwn_agreed, logAfter, boundAfter, cubic, sizes.1] using estimate
    · simpa only [cubic, sizes.1] using remainder
    · simpa only [cubic, sizes.1] using count
  case ecn_sync =>
    change row.ecn.ece_owed = r.ecn.ece_owed ∧ row.ecn.timer_hold = false ∧
      row.ecn.cwr_owed = (if TcpLayerTopTimersTickRtoShape.rtoProbe r then r.ecn.cwr_owed else
        match r.agreed.ecn with | .Off => r.ecn.cwr_owed | .On => true) ∧
      row.ecn.reduced_until = r.send.max at ecn
    obtain ⟨echo, hold, cwr, toMax⟩ := ecn
    have issKept : row.send.iss = r.send.iss := unchanged .sendIss (by decide)
    have maxKept : row.send.max = r.send.max := unchanged .sendMax (by decide)
    have finKept : row.send.fin = r.send.fin := unchanged .sendFin (by decide)
    -- The timeout's reduction is at the data sent so far: `reduced_until` reaches SND.MAX,
    -- which passes the data end and ISS (data is outstanding).
    have cover : max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) ≤
        row.ecn.reduced_until.val := by
      have hde := TcpLayerTier1.eceDataEnd_le_max row.send
      have hm : row.send.max.val = r.send.max.val := congrArg UScalar.val maxKept
      have hi : row.send.iss.val = r.send.iss.val := congrArg UScalar.val issKept
      have hr : row.ecn.reduced_until.val = r.send.max.val := congrArg UScalar.val toMax
      refine Nat.max_le.mpr ⟨?_, ?_⟩ <;> omega
    refine ecn_sync_backoff hrm (unchanged .state (by decide)) (unchanged .agreed (by decide))
      echo ?_ ?_ ?_ hold toMax maxKept issKept cover clk.val (rtoCong inc r row.congestion)
      (rtoR1Hit r clk) (rtoR1Report r clk)
    · intro before
      rw [cwr]
      cases zwp : TcpLayerTopTimersTickRtoShape.rtoProbe r <;> cases ec : r.agreed.ecn <;> simp [zwp, ec, before]
    · intro zero
      simpa only [zero, ↓reduceIte] using cwr
    · intro openWindow on
      simpa only [openWindow, on, Bool.false_eq_true, ↓reduceIte] using cwr
  case owed_sync =>
    refine owed_sync_backoff unchanged issUna unaNext ackOwed next outstanding (oldOnNewLog ?_)
    intro o mem
    simp [Fld.logReads] at mem
    subst o
    decide
  case alive_sync =>
    refine alive_sync_backoff unchanged alive hostFields.last_keep_alive_eq (oldOnNewLog ?_)
    intro o mem
    simp [Fld.logReads] at mem
    rcases mem with rfl | rfl <;> decide
  case ack_allowance_sync =>
    refine ack_allowance_sync_backoff hrm unchanged ackCause (oldOnNewLog ?_)
    intro o mem
    simp [Fld.logReads] at mem
    rcases mem with rfl | rfl <;> decide
  case ack_owed_read =>
    have allow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
        (l ++ es.map (closeEv nm inc.pair)) nm r (Inc.appendOwn inc (es.map Ev.entry)) := by
      refine oldOnNewLog ?_
      intro o mem
      simp [Fld.logReads] at mem
      rcases mem with rfl | rfl <;> decide
    have before : Fld.ack_owed_read.holds (bufLaw laws) (runsLaw laws)
        (l ++ es.map (closeEv nm inc.pair)) nm r (Inc.appendOwn inc (es.map Ev.entry)) := by
      refine Fld.ack_owed_read.log_frame hrm bounds (fun o mem => ?_) (rowMatchesInc_field hrm _)
      simp only [Fld.logReads, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact kept _ (by decide)
      · exact kept _ (by decide)
      · refine Obs.ackSince_kept ?_
        rw [entries_map_entry]
        exact TcpLayerTopTimersRtoRfc.rtoBackoffEntries_noAckSend _ _ _ _ _
    exact ack_owed_read_backoff hrm unchanged ackCause allow before
  case ack_timer_unacked =>
    exact ack_timer_unacked_backoff hrm (unchanged .state (by decide))
      (unchanged .recvUnack (by decide)) ackTimer
  case retrans_sync =>
    exact retrans_sync_backoff hrm bounds unchanged noTimeWait r2Syn retry.1 noSynProbe unaSince.1
      probeSince advice row.congestion
  case rto_sync =>
    exact rto_sync_backoff hrm (unchanged .state (by decide)) bounds hasSent outstandingInLog samples
      rto shortSyn retry.2.2.1 retry.2.2.2.1 clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
  case retrans_timer_ge_lastSend =>
    exact retrans_timer_ge_lastSend_backoff hrm unchanged due.1 due.2 deadline clk.val
      (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk)
  case karn_sync =>
    exact karn_sync_backoff clk.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r clk) (rtoR1Report r clk) karn
  case stream_closed =>
    show StreamClosed (network (Inc.appendOwn inc (es.map Ev.entry)).pair) inc.agreed
      (entries (Inc.appendOwn inc (es.map Ev.entry)).log)
    rw [appendOwn_entries, entries_map_entry, appendOwn_pair]
    -- an expiry the closures count takes no persist-probe exemption, so its cut to one SMSS
    -- and its CWR record are in its own entries
    have noProbe : onlyZeroWindowProbeOutstanding inc.agreed (proj (entries inc.log)) = false →
        TcpLayerTopTimersTickRtoShape.rtoProbe r = false := fun hz =>
      TcpLayerTopStreamClosedTim.rtoProbe_false hrm four noTimeWait issUna outstanding hz
    refine hrm.stream_closed.backoff ?_ ?_ ?_
    · intro hsome hect
      unfold rtoCong at hsome
      split at hsome
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp only [hc.1, Bool.true_and]
        exact hect
      · cases hsome
    · intro hest _ _ hz
      have hp := noProbe hz
      have hest' : established inc.agreed inc.proto = true := hest
      obtain ⟨hcw, hmss, hss⟩ := values hp hest'
      refine ⟨⟨row.congestion.cwnd.val, row.congestion.ssthresh.val, row.congestion.mss.val⟩,
        ?_, ?_, ?_⟩
      · unfold rtoCong
        rw [ite_eq_left (by rw [hp, hest']; rfl)]
      · show row.congestion.cwnd.val ≤ row.congestion.mss.val
        rw [hcw, hmss]
      · intro hnr
        rw [resent hest'] at hnr
        have hnlt : ¬ r.send.una < r.send_cold.timer_resent_end := by simpa using hnr
        show row.congestion.ssthresh.val ≤ lossThresholdFor (cubicOn (entries inc.log))
          (flightSize inc.agreed inc.proto) row.congestion.mss.val
        rw [flightSize_of_row hrm four issUna outstanding (span_of_room flight), hmss, hss,
          ite_eq_right hnlt]
    · intro _ hect _ hz
      show (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) = true
      rw [noProbe hz]
      exact hect

/-- The ordinary timeout updates the row's report flags and the host queue
with the same first R1 report. -/
theorem backoff_reports {r row : conn.Conn Bf Rn} {inc : Inc Msg} {clk : U64}
    {l : List (CallsEv Msg)} {nm : Nat}
    (fields : BackoffHostFields r row clk)
    (pending : r.reports.pending = true ↔ rowPendingReports r ≠ []) :
    let es := rtoEntries inc r row.congestion clk
    (row.reports.pending = true ↔ rowPendingReports row ≠ []) ∧
    ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ report, (nm, report) ∈ prs ↔ report ∈ rowPendingReports r) →
      ∃ prs', pendingReports (l ++ es.map (closeEv nm inc.pair)) = some prs' ∧
        prs'.Nodup ∧
        ∀ n report, (n, report) ∈ prs' ↔
          ((n, report) ∈ prs ∧ n ≠ nm) ∨ (n = nm ∧ report ∈ rowPendingReports row) := by
  dsimp only
  have hit : rtoR1Hit r clk = true ↔ RtoR1Due r clk := rtoR1Hit_iff r clk
  have reportFlags :
      (row.reports.pending = true ↔ rowPendingReports row ≠ []) ∧
      (∀ report, report ∈ rowPendingReports row ↔ report ∈ rowPendingReports r ∨
        (rtoR1Report r clk = true ∧ report = .excessiveRetransmission)) := by
    cases reached : rtoR1Hit r clk with
    | false =>
      have notDue : ¬ RtoR1Due r clk := fun due => by
        have impossible := hit.mpr due
        rw [reached] at impossible
        cases impossible
      have reports := (fields.no_advice notDue).1
      refine ⟨?_, ?_⟩
      · simpa only [rowPendingReports, reports] using pending
      · intro report
        simp [rowPendingReports, reports, rtoR1Report, reached]
    | true =>
      have reports := (fields.advice (hit.mp reached)).1
      have fresh : rtoR1Report r clk = TcpLayerTopTimersTickReturnRows.r1Fresh r := by
        cases advised : r.retrans.r1_advised <;> cases enabled : r.settings.reports <;>
          simp [rtoR1Report, reached, TcpLayerTopTimersTickReturnRows.r1Fresh, advised, enabled]
      refine ⟨TcpLayerTopTimersTickReturnEvents.pending_r1 reports pending, ?_⟩
      rw [fresh]
      exact TcpLayerTopTimersTickReturnEvents.rowPendingReports_r1 reports
  refine ⟨reportFlags.1, ?_⟩
  intro prs reads unique matched
  obtain ⟨next, readNext, uniqueNext, matchNext⟩ :=
    TcpLayerTopTimersTickReturnEvents.retEvs_prs (p := inc.pair) (t := clk.val)
      reportFlags.2 prs reads unique matched
  have foldReports (cong : Option CongestionVars) (cr na report : Bool) :
      pendingReportsFrom prs
        ((rtoBackoffEntries clk.val cong cr na report : List (Entry Msg)).map (closeEv nm inc.pair)) =
      some (if report then upsertReport prs nm .excessiveRetransmission else prs) := by
    cases cong <;> cases cr <;> cases na <;> cases report <;> rfl
  refine ⟨next, ?_, uniqueNext, matchNext⟩
  unfold pendingReports at reads readNext ⊢
  rw [pendingReportsFrom_append, reads, Option.bind_some,
    TcpLayerTopTimersTickReturnEvents.pendingReportsFrom_retAll] at readNext
  rw [pendingReportsFrom_append, reads, Option.bind_some, rtoEntries, foldReports]
  exact readNext

/-- The host reads the timeout entries in the same incarnation and keeps
the earlier incarnations in that record. -/
theorem host_reads_backoff {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {pre : List (Inc Msg)}
    {clk : U64} {r row : conn.Conn Bf Rn} {inc : Inc Msg} {nm : Nat}
    (reads : HostReads cfgOf secret 0 tcpEndpointConfig (toHostLog l) cs)
    (named : nm ∈ names (toHostLog l)) (last : cs nm = pre ++ [inc])
    (before : ∀ e ∈ toHostLog l, ∀ t, e.time = some t → t ≤ clk.val)
    (live : ended inc.proto = false)
    (valid : let es := rtoEntries inc r row.congestion clk
      (Inc.appendOwn inc (es.map Ev.entry)).Ok cfgOf secret 0 tcpEndpointConfig) :
    let es := rtoEntries inc r row.congestion clk
    HostReads cfgOf secret 0 tcpEndpointConfig (toHostLog (l ++ es.map (closeEv nm inc.pair)))
      (TcpLayerTopTimersTickReads.csAppend cs nm pre inc (es.map Ev.entry)) := by
  dsimp only
  rw [toHostLog_append, TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs]
  refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens reads named last rfl
    (rtoEntries inc r row.congestion clk) before ?_ ?_ ?_ ?_ valid
  · intro e member
    rcases mem_backoff member with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  · intro e member
    rcases mem_backoff member with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial
  · intro t member
    rcases mem_backoff member with impossible | ⟨_, impossible⟩ | impossible | impossible | impossible <;>
      cases impossible
  · intro endedAfter
    change ended (proj (entries (extendMany inc
      ((rtoEntries inc r row.congestion clk).map Ev.entry)).log)) = true at endedAfter
    rw [extendMany_log, entries_append_map, rtoEntries, proj_backoff, ended_cw] at endedAfter
    change ended inc.proto = true at endedAfter
    rw [live] at endedAfter
    cases endedAfter

/-- Adding the timeout's reduction event does not rearm TIME-WAIT. -/
theorem twAnchor_cw (cr : Bool) (t : Nat) (p : List Event) (a : Agreed) :
    twAnchor a (cwOpt cr t p) = twAnchor a p := by
  cases cr with
  | false => rfl
  | true =>
    have wait := timeWait_cw true t p a
    change timeWait a (p ++ [.cwndReduced t]) = timeWait a p at wait
    simp only [cwOpt, twAnchor, TcpProtoSpec.Progress.withPrefix_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, wait]
    cases seen : timeWait a p <;> simp [seen]

/-- A timeout event adds no receive to the existing ACK obligations. The
unchanged timer still covers them, or the row has taken the ACK into its plan. -/
theorem ack_deadline_backoff {cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc after : Inc Msg}
    (slot : SlotInv laws config key cs l clk ro ao i r) (active : ActiveAt laws cs l i r inc)
    (cr : Bool) (logEq : after.proto = cwOpt cr clk.val inc.proto) (agreed : after.agreed = inc.agreed)
    (state : row.state = r.state)
    (ready : row.owes = true) (keepAck : r.ack_owed = true → row.ack_owed = true)
    (handled : row.timers.ack = r.timers.ack ∨ row.ack_owed = true) :
    ∀ idx rx, after.proto[idx]? = some (.received rx) →
      needsAck after.agreed (after.proto.take idx) rx = true →
      (∀ k tx, idx < k → after.proto[k]? = some (.sent tx) →
        acksRx after.agreed (after.proto.take idx) rx tx = false) →
      row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
      ((row.ack_owed = true ∧ row.owes = true) ∨
       (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
         (AckDeferredBelow (l ++ es) (slotRecordId i row) rx ∨ rx.t + ackDelayMs ≤ clk.val)) ∨
       (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + ackDelayMs)) := by
  intro idx rx received needs later
  rw [logEq] at received
  have before : idx < inc.proto.length := by
    cases cr with
    | false =>
      obtain ⟨present, _⟩ := List.getElem?_eq_some_iff.mp received
      exact present
    | true =>
      by_contra outside
      simp only [cwOpt, List.getElem?_append_right (Nat.le_of_not_gt outside)] at received
      cases gap : idx - inc.proto.length <;> simp [gap] at received
  have read idx : idx < inc.proto.length → (cwOpt cr clk.val inc.proto)[idx]? = inc.proto[idx]? := by
    intro present
    cases cr <;> simp only [cwOpt, List.getElem?_append_left present]
  rw [read idx before] at received
  have prefixKept : (cwOpt cr clk.val inc.proto).take idx = inc.proto.take idx := by
    cases cr <;> simp only [cwOpt, List.take_append_of_le_length (Nat.le_of_lt before)]
  rw [agreed, logEq, prefixKept] at needs
  rw [agreed, logEq, prefixKept] at later
  obtain ⟨closed, listen, syn, debt⟩ := slot.ack_deadline_armed inc idx rx active received needs
    (fun k tx afterIdx valid => later k tx afterIdx (by
      obtain ⟨present, _⟩ := List.getElem?_eq_some_iff.mp valid
      rwa [read k present]))
  refine ⟨state ▸ closed, state ▸ listen, state ▸ syn, ?_⟩
  rcases debt with ⟨old, _⟩ | ⟨old, _, _⟩ | ⟨finite, due⟩
  · exact Or.inl ⟨keepAck old, ready⟩
  · exact Or.inl ⟨keepAck old, ready⟩
  · rcases handled with timer | ack
    · exact Or.inr (Or.inr ⟨timer ▸ finite, timer ▸ due⟩)
    · exact Or.inl ⟨ack, ready⟩

/-- The retransmission retains the idle obligations established by the actual
preceding idle step. Outstanding text makes both idle formulas independent of
the newly backed-off RTO. -/
theorem idle_bounds_backoff {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn}
    (slot : SlotInv laws config key cs l clk ro ao i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row) :
    (row.user_timeout_at ≠ seq.FAR → row.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple row.state ∧
      (row.send.una.val < row.send.max.val ∨
        (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))) ∧
    (row.timers.idle ≠ seq.FAR → IdleEligibleOrUserTimeoutActive row ∧
      ∃ t, t ≤ row.now.val ∧ t < row.timers.idle.val) ∧
    row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.keep_alive_ms = seq.FAR → row.keep_alive_owed = .No) ∧
    (row.idle = .Off → row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR ∧
      row.keep_alive_owed = .No) ∧
    (row.idle = .On → row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row) ∧
    KaOwedDue row := by
  obtain ⟨four, prior, _, _, _, _, _, ⟨idle, _, owed, keepAt, userAt, timer⟩, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fields, _, _, kept⟩ :=
    tick_rto_shape _ _ _ _ slot rfl branch run
  have bumped := TcpLayerTopTimersTickNow.slotInv_now_bump slot slot.row_now_le (le_refl clk.val)
  have ready := TcpLayerTopTimersTickCalmIdle.slotInv_owes_true bumped four
  have before := TcpLayerTopTimersTickCalmIdle.slotInv_idle_kept ready four rfl idle
  have idleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields idle
  have priorState := idleFields.state
  have sendKept := idleFields.send
  have beforeNow := idleFields.now
  obtain ⟨priorAnswered, _, _, _, _, _, _, _, _, priorIdle, priorUserMs, priorKeepMs,
    priorOutstanding, _⟩ := idleKept_more idle
  have state : row.state = prior.state :=
    (kept .state (by decide) : row.state = r.state).trans priorState.symm
  have una : row.send.una = prior.send.una :=
    (kept .sendUna (by decide) : row.send.una = r.send.una).trans (congrArg (·.una) sendKept).symm
  have iss : row.send.iss = prior.send.iss :=
    (kept .sendIss (by decide) : row.send.iss = r.send.iss).trans (congrArg (·.iss) sendKept).symm
  have maxSent : row.send.max = prior.send.max :=
    (kept .sendMax (by decide) : row.send.max = r.send.max).trans (congrArg (·.max) sendKept).symm
  have window : row.send.window = prior.send.window :=
    (kept .sendWindow (by decide) : row.send.window = r.send.window).trans (congrArg (·.window) sendKept).symm
  have idleEq : row.idle = prior.idle :=
    (kept .idle (by decide) : row.idle = r.idle).trans priorIdle.symm
  have userMs : row.user_timeout_ms = prior.user_timeout_ms :=
    (kept .userTimeoutMs (by decide) : row.user_timeout_ms = r.user_timeout_ms).trans
      priorUserMs.symm
  have keepMs : row.keep_alive_ms = prior.keep_alive_ms :=
    (kept .keepAliveMs (by decide) : row.keep_alive_ms = r.keep_alive_ms).trans
      priorKeepMs.symm
  have answered : row.probe_answered = prior.probe_answered :=
    (kept .probeAnswered (by decide) : row.probe_answered = r.probe_answered).trans priorAnswered.symm
  have clock : row.now = prior.now := fields.clock_eq.trans beforeNow.symm
  have outstanding : prior.send.una.val < prior.send.max.val := by
    rw [sendKept]
    exact branch.2.2.2.2.1
  have probes : row.probes_unanswered = prior.probes_unanswered := by
    have probeKept : prior.probes_unanswered = r.probes_unanswered := by
      rcases idle with rfl | ⟨_, middle, ka, ut, idleAt, wakeAt, change, rfl, _⟩
      · rfl
      rcases change with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
    exact (kept .probesUnanswered (by decide) : row.probes_unanswered = r.probes_unanswered).trans
      probeKept.symm
  have since : row.outstanding_since = prior.outstanding_since :=
    (kept .outstandingSince (by decide) : row.outstanding_since = r.outstanding_since).trans
      priorOutstanding.symm
  have keepDeadline : keepAliveDeadline row = keepAliveDeadline prior := by
    have notEmpty : prior.send.max ≠ prior.send.una := by
      intro h
      rw [h] at outstanding
      exact (Nat.lt_irrefl _ outstanding)
    simp [keepAliveDeadline, keepMs, state, maxSent, una, owed, notEmpty]
  have userDeadline : userTimeoutDeadline row = userTimeoutDeadline prior := by
    simp only [userTimeoutDeadline, userMs, state, una, iss, window, answered, maxSent, outstanding,
      since, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [userAt, userMs, state, una, maxSent, keepMs, probes] using before.user_timeout_valid
  · simpa only [IdleEligibleOrUserTimeoutActive, timer, clock, idleEq, keepAt, userAt, keepMs, userMs,
      owed, state, una, maxSent, window, answered, iss, probes] using before.idle_positive_and_eligible
  · obtain ⟨e1, e2, e3, e4, -⟩ := before.idle_deadlines_exact
    refine ⟨?_, ?_, ?_, ?_, fun _ hm => ?_⟩
    · simpa only [timer, keepAt, userAt] using e1
    · simpa only [keepMs, owed] using e2
    · simpa only [idleEq, keepAt, userAt, owed] using e3
    · simpa only [idleEq, keepAt, userAt, keepDeadline, userDeadline] using e4
    · rw [maxSent, una] at hm
      rw [hm] at outstanding
      exact absurd outstanding (Nat.lt_irrefl _)

/-- A function of either branch of a condition with the same value. -/
theorem ite_apply_eq {α β : Type} (f : α → β) {c : Prop} {inst : Decidable c} {a b : α} {x : β}
    (ha : f a = x) (hb : f b = x) : f (@ite α c inst a b) = x := by
  split
  · exact ha
  · exact hb

/-- `ReopenBody` reads its connection log through the pair and the settings
calls, which the backoff entries leave alone. -/
theorem reopenBody_backoff {inc prev : Inc Msg} {sv : conn.Incarnation} {settings : conn.Settings}
    {prevMax : U64} {ends : conn.Ends} {storLen nowv : Nat}
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool)
    (body : ReopenBody config key inc prev sv settings prevMax ends storLen nowv) :
    ReopenBody config key (Inc.appendOwn inc ((rtoBackoffEntries t cong cr na rep).map Ev.entry))
      prev sv settings prevMax ends storLen nowv := by
  unfold ReopenBody at body ⊢
  simp only [appendOwn_pair, appendOwn_entries, entries_map_entry, nagleOn, cubicOn, r2Now,
    userTimeoutNow, keepAliveNow, reportsOn, settingsNow, Settings.read, diffservNow, ttlNow,
    lastCall_backoff] at body ⊢
  exact body

/-- An ordinary backoff keeps the row's settings and its TIME-WAIT-at-FAR mark:
neither the idle step nor the expiry's backoff writes them. -/
theorem backoff_kept {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn}
    (slot : SlotInv laws config key cs l clk ro ao i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row) :
    row.settings = r.settings ∧ row.incarnation.tw_at_far = r.incarnation.tw_at_far := by
  obtain ⟨four, rowI, r2, _, _, _, _, ⟨idle, _⟩, timeout, _, _, _, shape, _⟩ :=
    tick_rto_shape _ _ _ _ slot rfl branch run
  obtain ⟨_, _, _, _, outstanding, noR2⟩ := branch
  have live := slot.slot_wf.connected
  obtain ⟨_, _, _, _, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _, _, a26, _⟩ :=
    live four
  obtain ⟨_, _, _, _, _, _, _, _, _, f10, _, _, _, _, _, _, _, _, f19, f20, f21⟩ :=
    TcpLayerTopTimersTickCalmIdle.idleKept_fields idle
  have keptI : rowI.settings = r.settings ∧
      rowI.incarnation.tw_at_far = r.incarnation.tw_at_far := by
    rcases idle with same | ⟨_, r1, ka, ut, it, wt, hr1, same, _⟩
    · rw [same]
      exact ⟨rfl, rfl⟩
    · rw [same]
      rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨rfl, rfl⟩
  have flight : rowI.send.una.val < rowI.send.max.val := by rw [f10]; exact outstanding
  obtain ⟨rtoRow, rtoRun, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    _ _ _ _ rowI clk (Nat.le_of_lt flight) (by rw [f10]; exact span_of_room a6) (by rw [f19]; exact a26.1)
    (by rw [f21]; exact slot.rtt_min_floor.2) (by rw [f21]; exact a17) (by rw [f20]; exact a18)
    (by rw [f20]; exact a19) (by rw [f20]; exact a20)
  have same : r2 = rtoRow := TcpLayerScoreboard.ok_inj (timeout.symm.trans rtoRun)
  have noR2I : ¬ RtoR2Hit rowI clk := fun hit => noR2 ((rtoR2Hit_idleKept idle).mp hit)
  rcases backoff noR2I with ⟨waiting, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, rowEq, _⟩
  · rw [waiting] at flight
    exact (Nat.lt_irrefl _ flight).elim
  · rw [shape, same, rowEq, ← keptI.1, ← keptI.2]
    exact ⟨ite_apply_eq (fun x : conn.Conn Bf Rn => x.settings) rfl rfl,
      ite_apply_eq (fun x : conn.Conn Bf Rn => x.incarnation.tw_at_far) rfl rfl⟩

/-- The live slot keeps its storage and sequence geometry through the actual
backoff. Its new incarnation is the one installed by the host step. -/
theorem slot_wf_backoff {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotInv laws config key cs l clk ro ao i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row)
    (last : (cs' (slotRecordId i row)).getLast? = some inc)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) row inc) :
    TcpLayerTopCloseFrame.SlotWf laws config cs' (l ++ es) i row := by
  obtain ⟨four, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, unaSince, probeSince, _, _, _, _,
    next, _, _, _, _, fields, _, _, kept⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have state : row.state = r.state := kept .state (by decide)
  have live : HasFourTuple row.state := state.symm ▸ four
  have sendBuf : row.send_buffer = r.send_buffer := kept .sendBuffer (by decide)
  have recvBuf : row.recv_buffer = r.recv_buffer := kept .recvBuffer (by decide)
  have early : row.early = r.early := kept .recvEarly (by decide)
  have una : row.send.una = r.send.una := kept .sendUna (by decide)
  have maxSent : row.send.max = r.send.max := kept .sendMax (by decide)
  have iss : row.send.iss = r.send.iss := kept .sendIss (by decide)
  have window : row.send.window = r.send.window := kept .sendWindow (by decide)
  have maxWindow : row.send.max_window = r.send.max_window := kept .sendMaxWindow (by decide)
  have agreed : row.agreed = r.agreed := kept .agreed (by decide)
  have recvNext : row.recv.next = r.recv.next := kept .recvNext (by decide)
  have recvEdge : row.recv.edge = r.recv.edge := kept .recvEdge (by decide)
  have irs : row.recv.irs = r.recv.irs := kept .recvIrs (by decide)
  have fin : row.send.fin = r.send.fin := kept .sendFin (by decide)
  have lastHeard : row.last_heard = r.last_heard := kept .lastHeard (by decide)
  have outstanding : row.outstanding_since = r.outstanding_since := kept .outstandingSince (by decide)
  have nextUna : row.send.next = r.send.una := by rw [next]; split <;> simp_all
  have timeForward : r.now.val ≤ row.now.val := by rw [fields.clock_eq]; exact slot.row_now_le
  have recvRing := slot.slot_wf.recv_ring
  have sendRing := slot.slot_wf.send_ring
  have recvCap := slot.slot_wf.recv_storage
  have sendCap := slot.slot_wf.send_storage
  have runCap := slot.slot_wf.early_rows
  have sackCap := slot.slot_wf.sacked_rows
  have recvRuns := slot.slot_wf.early_runs
  have ackDelay := slot.slot_wf.ack_delay_le
  have challenge := slot.slot_wf.challenge_le
  have keepAlive := slot.slot_wf.keep_alive_ms_ok
  have userTimeout := slot.slot_wf.user_timeout_ms_ok
  have idle := slot.slot_wf.idle_off_iff
  have bounds := slot.slot_wf.connected
  have sack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row := by
    unfold TcpLayerSackInv.SackBoardInv
    rw [fields.sacked_eq]
    exact TcpLayerSackInv.runs_clear_inv
      (runsLaw laws) r.sacked _ (row.send.una.val + 1) row.send.max.val rfl
  refine ⟨recvBuf.symm ▸ recvRing, sendBuf.symm ▸ sendRing, recvBuf.symm ▸ recvCap,
    sendBuf.symm ▸ sendCap, early.symm ▸ runCap, ?_, sack, ?_, fields.ack_delay_eq.symm ▸ ackDelay,
    by rw [fields.challenge_eq, (backoff_kept slot branch run).1]; exact challenge, ?_, ?_, ?_,
    fun closed => (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft live closed).elim,
    fun listening => (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft live listening).elim, ?_⟩
  · rw [fields.sacked_eq]; exact sackCap
  · rwa [early, recvNext, recvEdge, recvBuf]
  · exact (kept .keepAliveMs (by decide) : row.keep_alive_ms = r.keep_alive_ms).symm ▸ keepAlive
  · exact (kept .userTimeoutMs (by decide) : row.user_timeout_ms = r.user_timeout_ms).symm ▸ userTimeout
  · rw [(kept .idle (by decide) : row.idle = r.idle),
      (kept .keepAliveMs (by decide) : row.keep_alive_ms = r.keep_alive_ms),
      (kept .userTimeoutMs (by decide) : row.user_timeout_ms = r.user_timeout_ms)]
    exact idle
  · intro _
    have w := bounds four
    have ends : row.ends = r.ends := kept .ends (by decide)
    have checksumAfter : TxChecksumAndMtuOk row := by
      simpa only [TxChecksumAndMtuOk, ends, fields.tx_base_sum_eq, fields.tx_max_len_eq] using w.tx_checksum_mtu
    refine
      { iss_min := ?_,
        iss_le_una := ?_,
        una_le_next := ?_,
        next_le_max := ?_,
        max_lt_limit := ?_,
        send_room := ?_,
        send_window_limit := ?_,
        max_window_limit := ?_,
        send_shift_le := ?_,
        receive_shift_le := ?_,
        irs_min := ?_,
        irs_le_next := ?_,
        next_le_edge := ?_,
        window_limit := ?_,
        window_fits_shift := ?_,
        edge_lt_limit := ?_,
        config_valid := ?_,
        estimate_bounded := ?_,
        rto_min := ?_,
        rto_max := ?_,
        keep_alive_from := ?_,
        una_since := ?_,
        outstanding_since := ?_,
        last_heard := ?_,
        tx_checksum_mtu := ?_,
        congestion_wf := ?_,
        fin_sent := ?_,
        window_storage := ?_,
        probe_since := ?_,
        matched := ⟨inc, last, matched, ?_⟩ }
    all_goals try simp only [iss, una, nextUna, maxSent, window, maxWindow, agreed, recvNext, recvEdge, irs,
      fields.rtt_config_eq, fields.clock_eq, unaSince.1, outstanding, lastHeard, fin, recvBuf,
      sendBuf, probeSince, Nat.le_refl, true_and]
    exacts [w.iss_min, w.iss_le_una, Nat.le_of_lt branch.2.2.2.2.1, w.max_lt_limit,
      ⟨w.send_room.1, by
        have h6 := w.send_room.2
        rw [isnRoom_congr fields.isn_eq]
        unfold sendEnd textStart at h6 ⊢
        rw [iss, una, fin, sendBuf]
        exact h6⟩, w.send_window_limit, w.max_window_limit, w.send_shift_le, w.receive_shift_le,
      w.irs_min, w.irs_le_next, w.next_le_edge,
      w.window_limit, w.window_fits_shift, w.edge_lt_limit, w.config_valid, fields.rtt_bounded,
      fields.rto_lower, fields.rto_upper, fields.keep_alive_from_le,
      w.una_since.trans slot.row_now_le, w.outstanding_since.trans slot.row_now_le,
      w.last_heard.trans slot.row_now_le, checksumAfter,
      fields.congestion_wf, by simpa only [textStart, iss, una] using w.fin_sent, w.window_storage,
      w.probe_since.imp id (fun le => le.trans slot.row_now_le),
      by obtain ⟨_, _, _, g⟩ := w.matched; rw [fields.generation_eq]; exact g]

/-- Both timers on the live backoff have a valid arming time. A persist
deadline installed at the current clock is positive because a previously
armed retransmission timer has just expired. -/
theorem backoff_timer_bounds {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotInv laws config key cs l clk ro ao i r)
    (active : ActiveAt laws cs l i r inc)
    (branch : TickRtoBackoff r clk) (fields : BackoffHostFields r row clk)
    (deadline : row.timers.retransmit.val = min (clk.val + row.rtt.rto.val) seq.FAR.val)
    (next : row.send.next = (if r.send.una = r.send.iss then r.send.iss else r.send.una))
    (una : row.send.una = r.send.una) :
    (row.timers.retransmit ≠ seq.FAR → ∃ t, t ≤ row.now.val ∧
      min (t + max 1000 row.rtt.rto.val) seq.FAR.val ≤ row.timers.retransmit.val) ∧
    (row.timers.persist ≠ seq.FAR → ∃ t, t ≤ row.now.val ∧
      min (t + 1) seq.FAR.val ≤ row.timers.persist.val) ∧
    row.send.next = row.send.una := by
  refine ⟨fun _ => ⟨clk.val, ?_, ?_⟩, ?_, ?_⟩
  · rw [fields.clock_eq]
  · rw [Nat.max_eq_right fields.rto_lower, deadline]
  · intro finite
    obtain ⟨due, beforeFar⟩ := branch.2.2.2.1
    rcases fields.persist_eq with far | ⟨current, -⟩ | old
    · exact (finite far).elim
    · have oldFinite : r.timers.retransmit ≠ seq.FAR := by
        intro far
        rw [far] at beforeFar
        exact (Nat.lt_irrefl _ beforeFar)
      obtain ⟨t, _, armed⟩ := slot.rto_floor inc active oldFinite
      have unclipped : t + max 1000 r.rtt.rto.val ≤ seq.FAR.val := by
        by_contra outside
        rw [Nat.min_eq_right (by omega)] at armed
        omega
      rw [Nat.min_eq_left unclipped] at armed
      have rtoFloor := Nat.le_max_left 1000 r.rtt.rto.val
      refine ⟨clk.val - 1, ?_, ?_⟩
      · rw [fields.clock_eq]; omega
      · rw [current]
        exact (Nat.min_le_left _ _).trans (by omega)
    · obtain ⟨t, armedAt, armed⟩ := slot.persist_floor inc active (fun far => finite (old.trans far))
      exact ⟨t, by rw [fields.clock_eq]; exact armedAt.trans slot.row_now_le, old ▸ armed⟩
  · rw [next, una]
    split <;> rename_i same
    · exact same.symm
    · rfl

/-- The arrival tick writes the live timeout result in its original slot
and extends just that slot's incarnation. -/
theorem slot_step_backoff {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {init : List (Inc Msg)}
    {clk : U64} {ro ao closed : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (slot : SlotInv laws config key cs l clk ro ao i r)
    (present : SlotSome mem s i r)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some r, back))
    (last : cs (slotRecordId i r) = init ++ [inc])
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row)
    (tick : Tcp.tick_row_for_take mem s i clk = ok (closed, s')) :
    let nm := slotRecordId i r
    let es := rtoEntries inc r row.congestion clk
    let after := Inc.appendOwn inc (es.map Ev.entry)
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
    closed = false ∧ TcpLayerTopTimersTickRelOut.TickFrame mem s s' i ∧ SlotSome mem s' i row ∧
      s'.reports_owed = (row.reports.pending || s.reports_owed) ∧
      s'.advice_owed = (row.retrans.negative_advice_owed || s.advice_owed) ∧
      TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l
        (es.map (closeEv nm inc.pair)) clk.val i r row init inc after := by
  dsimp only
  obtain ⟨four, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    fields, _, _, unchanged⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have state : row.state = r.state := unchanged .state (by decide)
  have live : row.state ≠ .Closed := by
    rw [state]
    intro closedState
    rw [closedState] at four
    exact four
  have oldLive : r.state ≠ .Closed := fun closedState => live (state.trans closedState)
  have matched := TcpLayerTopTimersTickNow.rmi_last_of_slot (inc := inc) slot oldLive (by rw [last]; simp)
  have due : (r.timers.wake.val ≤ clk.val ∧ r.timers.wake.val < seq.FAR.val) ∨
      (clk = seq.FAR ∧ r.incarnation.tw_at_far = true) := Or.inl branch.2.1
  have actual : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk row := by
    simp only [TcpLayerTopTimersTickTake.TickRun, due, ↓reduceIte]
    rw [TcpLayerTopTimersTickHost.output_tick_bumped]
    exact run
  rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i clk r row back read actual,
    state, TcpLayerTopTimersTickRelOut.backToListen_same] at tick
  simp only [Bool.false_eq_true, ↓reduceIte] at tick
  obtain ⟨returned, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj tick)
  have closedResult : closed = false := by
    cases marked : TcpLayerTopTimersTickTake.stateClosed r.state
    · exact returned.symm.trans marked
    · exact (live (state.trans ((TcpLayerTopTimersTickRelOut.stateClosed_iff r.state).mp marked))).elim
  have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) read
  refine ⟨closedResult, TcpLayerTopTimersTickRelOut.tickFrame_of_slotUpdate update rfl rfl,
    TcpLayerTopTimersTickRelOut.slotSome_of_slotUpdate update present, rfl, rfl, ?_⟩
  refine {
    slot := present
    at_row := update.at_row
    count := update.count
    other := update.other
    generation_eq := fields.generation_eq
    cs_nm := last
    cs'_nm := ?_
    cs'_other := ?_
    start_eq := rfl
    pair_eq := rfl
    carried_eq := rfl
    agreed_eq := rfl
    match0 := matched
    quiet := ?_
    clk_le := le_rfl
    reports_owed := TcpLayerTopTimersTickHost.raiseFlags_ro }
  · simp [TcpLayerTopTimersTickReads.csAppend, extendMany, Inc.appendOwn]
  · intro n other
    simp [TcpLayerTopTimersTickReads.csAppend, other]
  · intro ev member
    rw [TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs, List.map_map] at member
    obtain ⟨entry, found, rfl⟩ := List.mem_map.1 member
    have inBackoff : entry ∈ rtoEntries inc r row.congestion clk := found
    rcases mem_backoff inBackoff with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
      exact ⟨_, rfl, rfl, rfl⟩

/-- The actual live timeout installs a well-formed, ready slot whose
incarnation is the one extended by the host write. -/
theorem slot_inv_backoff {s s' : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {init : List (Inc Msg)}
    {clk : U64} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotInv laws config key cs l clk s.reports_owed s.advice_owed i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row)
    (reports : s'.reports_owed = (row.reports.pending || s.reports_owed))
    (advice : s'.advice_owed = (row.retrans.negative_advice_owed || s.advice_owed))
    (step : let es := rtoEntries inc r row.congestion clk
      TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l
        (es.map (closeEv (slotRecordId i r) inc.pair)) clk.val i r row init inc
        (Inc.appendOwn inc (es.map Ev.entry)))
    (matched : let es := rtoEntries inc r row.congestion clk
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es.map (closeEv (slotRecordId i r) inc.pair))
        (slotRecordId i r) row (Inc.appendOwn inc (es.map Ev.entry))) :
    SlotInv laws config key cs' (l ++ (rtoEntries inc r row.congestion clk).map
      (closeEv (slotRecordId i r) inc.pair)) clk s'.reports_owed s'.advice_owed i row := by
  dsimp only at step matched
  let es := rtoEntries inc r row.congestion clk
  let after := Inc.appendOwn inc (es.map Ev.entry)
  have logged : after.proto = cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) clk.val inc.proto := by
    change proj (entries (Inc.appendOwn inc ((rtoEntries inc r row.congestion clk).map Ev.entry)).log) = _
    rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
    rfl
  obtain ⟨four, _, _, _, _, _, _, _, _, _, _, _, _, _, deadline, _, _, _, _, _, _, keepAck, _,
    next, _, _, _, _, fields, ready, handled, kept⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have state : row.state = r.state := kept .state (by decide)
  have una : row.send.una = r.send.una := kept .sendUna (by decide)
  have iss : row.send.iss = r.send.iss := kept .sendIss (by decide)
  have maxSent : row.send.max = r.send.max := kept .sendMax (by decide)
  have fin : row.send.fin = r.send.fin := kept .sendFin (by decide)
  have recvBuf : row.recv_buffer = r.recv_buffer := kept .recvBuffer (by decide)
  have sendBuf : row.send_buffer = r.send_buffer := kept .sendBuffer (by decide)
  have recvEdge : row.recv.edge = r.recv.edge := kept .recvEdge (by decide)
  have recvNext : row.recv.next = r.recv.next := kept .recvNext (by decide)
  have recvFin : row.recv.fin = r.recv.fin := kept .recvFin (by decide)
  have recvEarly : row.early = r.early := kept .recvEarly (by decide)
  have ends : row.ends = r.ends := kept .ends (by decide)
  have agreed : row.agreed = r.agreed := kept .agreed (by decide)
  have priorLast : (cs (slotRecordId i r)).getLast? = some inc := by rw [step.cs_nm]; simp
  have active : ActiveAt laws cs l i r inc :=
    ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, priorLast, step.match0⟩
  have recordId := TcpLayerTopFrameHost.recordId_eq step
  have last : (cs' (slotRecordId i row)).getLast? = some after := by
    rw [recordId, step.cs'_nm]
    simp [after, es]
  have current (c : Inc Msg) (a : ActiveAt laws cs' (l ++ es.map (closeEv (slotRecordId i r) inc.pair))
      i row c) : c = after := by
    have read := a.2.1
    rw [last] at read
    exact (Option.some.inj read).symm
  have currentMatch : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ es.map (closeEv (slotRecordId i r) inc.pair)) (slotRecordId i row) row after := by
    rw [recordId]
    exact matched
  have clockForward : r.now.val ≤ row.now.val := by rw [fields.clock_eq]; exact slot.row_now_le
  have owed : RowReadyOrDeferred row := Or.inl ready
  have retransmitArmed : row.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val := by
    by_cases saturated : row.timers.retransmit = seq.FAR
    · right
      rw [saturated] at deadline
      have bounded : seq.FAR.val ≤ clk.val + row.rtt.rto.val := by
        rw [deadline]
        exact Nat.min_le_left _ _
      exact bounded.trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
    · exact Or.inl saturated
  obtain ⟨rtoFloor, persistFloor, persistNext⟩ :=
    backoff_timer_bounds slot active branch fields deadline next una
  obtain ⟨timeout, eligible, idleDeadlines⟩ := idle_bounds_backoff slot branch run
  refine {
    row_now_le := by rw [fields.clock_eq]
    row_ecn_hold_clock := fun _ _ _ far =>
      rto_clock_near_max fields.rto_upper (retransmitArmed.resolve_left (fun ne => ne far))
    row_fresh_isn := slot.row_fresh_isn.of_parts (congrArg conn.ReopenState.from_tw fields.reopen_eq)
      fields.isn_eq state maxSent iss (kept .ends (by decide)) fields.isn_chosen_at_eq (Nat.le_refl _)
    reports_owed_sound := ?_
    advice_owed_sound := ?_
    cold_mask_sound := fields.cold_sound
    live_no_reset := by simpa only [state, fields.reset_eq] using slot.live_no_reset
    live_no_close_report := by simpa only [state, fields.close_report_eq] using slot.live_no_close_report
    est_fin_none := by simpa only [state, fin] using slot.est_fin_none
    est_recv_fin := by simpa only [state, recvFin] using slot.est_recv_fin
    rx_shift_eq := by simpa only [recvBuf] using slot.rx_shift_eq
    retrans_limits_wf := by
      simpa only [fields.syn_limit_eq] using slot.retrans_limits_wf
    syn_una_iss_sync := by simpa only [state, una, iss] using slot.syn_una_iss_sync
    ts_offset_sync := ?_
    receive_shift_sync := by simpa only [state, agreed] using slot.receive_shift_sync
    pre_sync_clean := by
      simpa only [state, recvEdge, recvNext, fin, recvFin, recvBuf, maxSent, iss, agreed, recvEarly] using
        slot.pre_sync_clean
    send_max_le_buf := by simpa only [state, maxSent, fin, una, iss, textStart, sendBuf] using slot.send_max_le_buf
    slot_wf := slot_wf_backoff slot branch run last currentMatch
    reopen_saved_sync := ?_
    rto_floor := fun _ _ => rtoFloor
    persist_floor := fun _ _ => persistFloor
    persist_at_una := fun _ _ _ => Or.inl persistNext
    time_wait_exact := ?_
    time_wait_only := ?_
    user_timeout_valid := timeout
    idle_positive_and_eligible := eligible
    idle_deadlines_exact := idleDeadlines
    rtt_min_floor := by simpa only [fields.rtt_config_eq] using slot.rtt_min_floor
    timers_wake_eq := fields.wake_eq
    owed_conn_replies := fun _ _ _ => owed
    active_open_syn_due := fun _ _ _ _ => Or.inl owed
    ack_deadline_armed := ?_
    unacked_rto_armed := fun _ _ _ _ =>
      ⟨by rw [una, maxSent]; exact branch.2.2.2.2.1, Or.inr (retransmitArmed.imp id Or.inl)⟩
    unacked_retransmit_armed := fun _ _ _ => retransmitArmed.imp id (fun b => Or.inl (Or.inl b))
    zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl owed, fun _ => Or.inl owed⟩
    fin_queued_progress := fun _ _ _ => Or.inl owed
    fin_queued_ready := fun _ _ _ _ _ _ => owed
    unsent_progress := fun _ _ _ _ _ _ => Or.inl owed
    pending_reset_tracked := fun _ => ready
    pending_report_pullable := fun c activeAfter pending => by
      obtain rfl := current c activeAfter
      exact (pending currentMatch.no_pending_obl).elim }
  · intro quiet
    rw [reports] at quiet
    exact (Bool.or_eq_false_iff.mp quiet).1
  · intro quiet
    rw [advice] at quiet
    exact (Bool.or_eq_false_iff.mp quiet).1
  · simpa only [state, ends, fields.ts_offset_eq] using slot.ts_offset_sync
  · intro c activeAfter reopened
    obtain rfl := current c activeAfter
    rw [fields.reopen_eq] at reopened
    obtain ⟨syn, started, sv, pre, prev, saved, before, body, bodySeat⟩ :=
      slot.reopen_saved_sync inc active reopened
    have records : init = pre ++ [prev] := by
      have same : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
        rw [← step.cs_nm, before]
        simp
      exact List.append_inj_left' same rfl
    refine ⟨state.trans syn, step.start_eq.trans started, sv, pre, prev,
      by rw [fields.reopen_eq]; exact saved,
      by rw [recordId, step.cs'_nm, records]; simp [after, es], ?_,
      TcpLayerTopInv.ReopenSeatIss.frame bodySeat iss (by rw [fields.reopen_eq])
        (fun hd => ⟨fields.isn_eq.trans hd, maxSent⟩)⟩
    have retimed := reopenBody_now_mono body clockForward
    rw [fields.reopen_eq, ends, recvBuf, (backoff_kept slot branch run).1]
    exact reopenBody_backoff clk.val (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
      (rtoR1Hit r clk) (rtoR1Report r clk) retimed
  · intro c activeAfter waiting
    exfalso
    have flat := matched.tw_una_max waiting
    rw [una, maxSent] at flat
    have outstanding := branch.2.2.2.2.1
    rw [flat] at outstanding
    exact Nat.lt_irrefl _ outstanding
  · simpa only [state, fields.time_wait_eq, (backoff_kept slot branch run).2] using
      slot.time_wait_only
  · intro c idx rx activeAfter
    obtain rfl := current c activeAfter
    exact ack_deadline_backoff slot active _ logged step.agreed_eq state ready keepAck handled idx rx

/-- The exact host suffix and preserved row histories of an ordinary backoff. -/
def TickBackoffOut (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (s s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (i : Usize) (r row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  let es := rtoEntries inc r row.congestion s.clock
  let suffix := es.map (closeEv (slotRecordId i r) inc.pair)
  let after := Inc.appendOwn inc (es.map Ev.entry)
  TimerResentRange row after ∧
  TimerResendCursor row ∧
  (RttSpec.Precision.ContainsEstimate (RttProofs.tcp r.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) ∧
  SlotSome mem s' i row ∧
  TcpTopRel mem laws config key s' (l ++ suffix) h ∧
  (tcpHostForm config.receive_bytes key).At s.clock.val suffix ∧
  (∀ e ∈ suffix, (tcpHostForm config.receive_bytes key).Own e) ∧
  TcpLayerTopTimersTickRelOut.TickFrame mem s s' i ∧
  Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l suffix s.clock.val s.clock.val ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ suffix)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ suffix) ∧
      NotBeforeInv mem laws s' cs' (l ++ suffix) ∧
      DueInv mem laws s' cs' (l ++ suffix) ∧
      ∀ n, n ≠ slotRecordId i r → cs' n = cs n

/-- Backoff leaves the retransmission evidence available to every later slot. -/
theorem TickBackoffOut.other_timer_resent_range
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize}
    {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (tick : TickBackoffOut laws config key s s' cs l h i r row inc)
    (before : ∀ j later, i < j → SlotSome mem s j later → ∀ init next,
      cs (slotRecordId j later) = init ++ [next] → TimerResentRange later next) :
    let suffix := (rtoEntries inc r row.congestion s.clock).map (closeEv (slotRecordId i r) inc.pair)
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ suffix)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ suffix) ∧
      NotBeforeInv mem laws s' cs' (l ++ suffix) ∧ DueInv mem laws s' cs' (l ++ suffix) ∧
      ∀ j later, i < j → SlotSome mem s' j later → ∀ init next,
        cs' (slotRecordId j later) = init ++ [next] → TimerResentRange later next := by
  obtain ⟨_, _, _, _, _, _, _, frame, _, cs', reads, rows, notBefore, due, records⟩ := tick
  refine ⟨cs', reads, rows, notBefore, due, ?_⟩
  intro j later laterIndex present init next latest
  have other : j ≠ i := fun same => (lt_irrefl i) (same ▸ laterIndex)
  have different : slotRecordId j later ≠ slotRecordId i r :=
    fun same => other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
  rw [records _ different] at latest
  exact before j later laterIndex ((frame.slotSome_iff_of_ne other).mp present) init next latest

#print axioms TickBackoffOut.other_timer_resent_range

/-- The actual arrival tick preserves the host relation on a live timeout.
The same prefix carries the resend marks, and the expiry rewinds the cursor. -/
theorem tick_row_out_backoff {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {init : List (Inc Msg)} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some r, back))
    (last : cs (slotRecordId i r) = init ++ [inc])
    (branch : TickRtoBackoff r s.clock)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock = ok row)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (range : TimerResentRange r inc)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc r s.clock) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickBackoffOut laws config key s s' cs l h i r row inc := by
  let nm := slotRecordId i r
  let es := rtoEntries inc r row.congestion s.clock
  let evs := es.map (closeEv nm inc.pair)
  let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
  let after := Inc.appendOwn inc (es.map Ev.entry)
  let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
  let installed : Tcp M Bf Rn Rw Ow :=
    TcpLayerTopTimersTickTake.raiseFlags row { s with rows := back (some row) }
  have slot := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  obtain ⟨four, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, congestion, loss,
    fields, _, _, kept⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have state : row.state = r.state := kept .state (by decide)
  have live := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four
  have latest : (cs nm).getLast? = some inc := by rw [last]; simp
  have matched := TcpLayerTopTimersTickNow.rmi_last_of_slot (inc := inc) slot live latest
  have wf := slot.slot_wf.connected
  obtain ⟨_, issUna, _, _, _, flight, _⟩ := wf four
  have resent := resent_by_timer_of_range matched four issUna branch.2.2.2.2.1 (span_of_room flight) range
  have afterRange : TimerResentRange row after :=
    timer_resent_range_backoff range (kept .sendUna (by decide)) (kept .sendMax (by decide))
      loss.1 s.clock.val (rtoCong inc r row.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
      (rtoR1Hit r s.clock) (rtoR1Report r s.clock)
  have named : nm ∈ names (toHostLog l) := matched.in_names
  have member : inc ∈ cs nm := by rw [last]; simp
  have valid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
  have samples : RttSamplesOk inc.agreed (entries inc.log) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := valid
    exact sampleRule
  have oldTimes := rel.clock_inv.host_time_le
  have timed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (reads.1 nm named)
    (fun ev found ta eq => oldTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
    inc member
  have episodeSpan : established inc.agreed inc.proto = true → r.congestion.recovery = .Fast →
      r.send.max.val + max r.send_cold.loss_flight.val 1 - (r.congestion.recover.val + 1) < 2147483648 := by
    intro opened fast
    exact TcpLayerTopDataCong.episode_span_of_saved_flight matched four opened (span_of_room flight)
      (saved_flight_from_log matched valid four opened fast) fast
  have historyAfter : established inc.agreed inc.proto = true → rowAvoidanceHistory row after := by
    intro opened
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, prior⟩ := matched.cong_sync four opened
    exact rowAvoidanceHistory_backoff r row inc s.clock.val (rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) (rtoR1Hit r s.clock) (rtoR1Report r s.clock)
      prior.2.1 (kept .sendUna (by decide)) (kept .sendMax (by decide)) congestion.2.2.2.2.1
  obtain ⟨validAfter, _, matchAfter, containsAfter⟩ :=
    row_matches_backoff slot matched branch run samples valid timed resent retry episodeSpan
      historyAfter
  have hostRead : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) records := host_reads_backoff reads named last oldTimes matched.not_ended validAfter
  have due : (r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val) ∨
      (s.clock = seq.FAR ∧ r.incarnation.tw_at_far = true) := Or.inl branch.2.1
  have actual : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
    simp only [TcpLayerTopTimersTickTake.TickRun, due, ↓reduceIte]
    rw [TcpLayerTopTimersTickHost.output_tick_bumped]
    exact run
  have liveResult : TcpLayerTopTimersTickTake.stateClosed r.state = false := by
    cases answer : TcpLayerTopTimersTickTake.stateClosed r.state
    · rfl
    · exact (live ((TcpLayerTopTimersTickRelOut.stateClosed_iff _).mp answer)).elim
  have selectedTick : Tcp.tick_row_for_take mem s i s.clock = ok (false, installed) := by
    rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back read actual,
      state, TcpLayerTopTimersTickRelOut.backToListen_same]
    simp only [Bool.false_eq_true, ↓reduceIte, liveResult, installed]
  obtain ⟨_, _, _, reportFlags, adviceFlags, step⟩ :=
    slot_step_backoff slot present read last branch run selectedTick
  have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) read
  have goodSlot := slot_inv_backoff slot branch run reportFlags adviceFlags step matchAfter
  have logEq : after.proto = cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) s.clock.val inc.proto := by
    change proj (entries (Inc.appendOwn inc ((rtoEntries inc r row.congestion s.clock).map Ev.entry)).log) = _
    rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
    rfl
  obtain ⟨_, _, _, pending, _⟩ := rel.host_queue.pending_reports_match
  obtain ⟨pendingAfter, reportsAfter⟩ := backoff_reports fields (pending i r present)
  have facts : ∀ e ∈ es,
      let x := closeEv nm inc.pair e
      let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
      x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s.clock.val ∧
      tag.ev.isOpen = false ∧ tag.ev.time = some s.clock.val ∧ ∀ owed, owedStep owed x = some owed := by
    intro e found
    change e ∈ rtoEntries inc r row.congestion s.clock at found
    rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have quiet : ∀ x ∈ evs,
      x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s.clock.val ∧
      ∀ owed, owedStep owed x = some owed := by
    intro x found
    obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := closeEv nm inc.pair)).1 found
    obtain ⟨a, b, c, d, time, _, _, owed⟩ := facts entry member
    exact ⟨a, b, c, d, time, owed⟩
  have tagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some s.clock.val := by
    intro x found
    obtain ⟨entry, member, rfl⟩ :=
      (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
    obtain ⟨_, _, _, _, _, openCall, time, _⟩ := facts entry member
    exact ⟨openCall, time⟩
  have framed : TcpTopRel mem laws config key installed (l ++ evs) h ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ evs)) cs' ∧
        RowsInv mem laws config key installed cs' (l ++ evs) ∧
        NotBeforeInv mem laws installed cs' (l ++ evs) ∧
        DueInv mem laws installed cs' (l ++ evs) ∧
        (∀ n, n ≠ slotRecordId i r → cs' n = cs n) ∧ cs' = records := by
    refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
      (recordsFit := fun cs' => cs' = records)
      (hdtw := fun _ _ _ _ => TcpLayerTopInv.DeferredTwLive.of_ne (by
        rw [state]; intro htw
        exact (Nat.ne_of_lt branch.2.2.2.1.2)
          (congrArg UScalar.val (matched.tw_retransmit_clear htw))))
      rel present update
      TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
      fields.generation_eq (kept .ends (by decide)) (kept .bound (by decide)) fields.reset_eq
      live (Or.inl state) (fun _ bit => ⟨live, fields.deferred_eq ▸ bit⟩)
      (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
      (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close (by
        intro e found _
        rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
          intro equal <;> cases equal)) (TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared (by
        intro e found _
        rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
          intro equal <;> cases equal))
      (fun x found => (tagQuiet x found).1) (fun x found => (tagQuiet x found).2)
      (fun x found => by obtain ⟨a, b, c, d, _⟩ := quiet x found; exact ⟨a, b, c, d⟩)
      (fun x found => (quiet x found).2.2.2.2.1)
      (fun owed x found => (quiet x found).2.2.2.2.2 owed)
      reportsAfter pendingAfter reads rows notBefore dueBefore ?_
    · intro _
      refine ⟨records, after, hostRead, step.cs'_other, ?_, ?_, ?_, ?_, goodSlot,
        (fun impossible => (live (state.symm.trans impossible)).elim), (fun _ => matchAfter), rfl⟩
      · intro c found
        have installedLast : records (slotRecordId i r) = init ++ [after] := step.cs'_nm
        rw [installedLast] at found
        rw [last, List.dropLast_concat]
        rcases List.mem_append.1 found with present | final
        · exact Or.inl present
        · exact Or.inr (List.mem_singleton.1 final)
      · exact rows.reopen_no_syn_data nm named inc member
      · intro listening
        have ended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen after.toConn listening
        change TcpProtoSpec.ended after.proto = true at ended
        rw [logEq, ended_cw, matched.not_ended] at ended
        cases ended
      · rw [logEq, crossingSyns_cw, ourSyns_cw, peerSyns_cw]
        exact rows.all_syns_ws nm named inc member
  have installedEq : s' = installed :=
    congrArg Prod.snd (TcpLayerScoreboard.ok_inj (tick.symm.trans selectedTick))
  have atClock : (tcpHostForm config.receive_bytes key).At s.clock.val evs :=
    TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (quiet x found).2.2.2.2.1)
  have own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes key).Own e :=
    fun x found => ⟨(quiet x found).1, (quiet x found).2.1⟩
  have rowOut := TcpLayerTopTimersTickRelOut.tick_row_out_of_due present read due actual (Or.inl state)
    ⟨evs, framed.1, atClock, own⟩ tick
  obtain ⟨chosen, postReads, postRows, postNotBefore, postDue, otherRecords, same⟩ := framed.2
  subst chosen
  have timed : Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l evs s.clock.val s.clock.val :=
    (TcpLayerTopTimersTickRtoRmiLog.onTime_backoff_of_step rel reads rows framed.1
      postReads postRows step update.clock live state logEq atClock own
      (fun _ found t feedback same => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
        cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at same)).2.2
  refine ⟨rowOut, afterRange, timer_resend_cursor_backoff slot branch run, containsAfter,
    ?_, ?_, atClock, own, ?_, timed, ?_⟩
  · rw [installedEq]
    exact TcpLayerTopFrameHost.slot_at step
  · simpa only [installedEq] using framed.1
  · rw [installedEq]
    exact TcpLayerTopTimersTickRelOut.tickFrame_of_slotUpdate update rfl rfl
  · rw [installedEq]
    exact ⟨records, postReads, postRows, postNotBefore, postDue, otherRecords⟩

/-- The ordinary timeout leaves the row ready. It keeps or takes responsibility
for each old delayed ACK and adds no received segment to the log. -/
theorem changed_due_backoff {s s' : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {init : List (Inc Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotInv laws config key cs l clk ro ao i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row)
    (before : DueInv mem laws s cs l)
    (clock : clk.val ≤ s'.clock.val)
    (step : let es := rtoEntries inc r row.congestion clk
      TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l
        (es.map (closeEv (slotRecordId i r) inc.pair)) clk.val i r row init inc
        (Inc.appendOwn inc (es.map Ev.entry))) :
    let es := rtoEntries inc r row.congestion clk
    TcpLayerTopFrameHostDue.ChangedDue mem laws s' cs'
      (l ++ es.map (closeEv (slotRecordId i r) inc.pair)) i row
      (Inc.appendOwn inc (es.map Ev.entry)) := by
  dsimp only at step ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, deadline, _, _, _, _, _, _, keptAck, _, _, _, _, _, _, _,
    owes, handled, unchanged⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have ready : RowReadyOrDeferred row := Or.inl owes
  have state : row.state = r.state := unchanged .state (by decide)
  have una : row.send.una = r.send.una := unchanged .sendUna (by decide)
  have maxSent : row.send.max = r.send.max := unchanged .sendMax (by decide)
  have outstanding : row.send.una.val < row.send.max.val := by rw [una, maxSent]; exact branch.2.2.2.2.1
  let es := rtoEntries inc r row.congestion clk
  let after := Inc.appendOwn inc (es.map Ev.entry)
  have protoAfter : after.proto = cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) clk.val inc.proto := by
    change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
    rw [appendOwn_entries, entries_map_entry]
    exact proj_backoff _ _ _ _ _ _
  have ackHistory : TcpLayerTopFrameHostDue.NoNewAck inc after := by
    intro idx rx received needs unanswered
    change after.proto[idx]? = some (.received rx) at received
    change needsAck inc.agreed (after.proto.take idx) rx = true at needs
    change ∀ k tx, idx < k → after.proto[k]? = some (.sent tx) →
      acksRx inc.agreed (after.proto.take idx) rx tx = false at unanswered
    rw [protoAfter] at received needs unanswered
    cases reduced : (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) <;>
      simp only [reduced, cwOpt] at received needs unanswered
    · exact ⟨received, needs, unanswered⟩
    · change (inc.proto ++ [Event.cwndReduced clk.val])[idx]? = some (.received rx) at received
      have earlier : idx < inc.proto.length := by
        by_contra late
        rw [List.getElem?_append_right (Nat.le_of_not_lt late)] at received
        cases offset : idx - inc.proto.length <;> simp [offset] at received
      rw [List.getElem?_append_left earlier] at received
      change needsAck inc.agreed ((inc.proto ++ [Event.cwndReduced clk.val]).take idx) rx = true at needs
      change ∀ k tx, idx < k → (inc.proto ++ [Event.cwndReduced clk.val])[k]? = some (.sent tx) →
        acksRx inc.agreed ((inc.proto ++ [Event.cwndReduced clk.val]).take idx) rx tx = false at unanswered
      rw [List.take_append_of_le_length (Nat.le_of_lt earlier)] at needs unanswered
      refine ⟨received, needs, fun k tx order sent => ?_⟩
      have oldIndex := (List.getElem?_eq_some_iff.mp sent).1
      exact unanswered k tx order (by rw [List.getElem?_append_left oldIndex]; exact sent)
  refine
    { owed_conn_replies := fun _ _ => ready
      active_open_syn_due := fun _ _ _ => Or.inl ready
      ack_deadline_armed := ?_
      unacked_rto_armed := fun _ _ _ => ⟨outstanding, Or.inl ready⟩
      unacked_retransmit_armed := fun _ _ => by
        by_cases saturated : row.timers.retransmit = seq.FAR
        · rw [saturated] at deadline
          have bounded : seq.FAR.val ≤ clk.val + row.rtt.rto.val := by
            rw [deadline]
            exact Nat.min_le_left _ _
          exact Or.inr (Or.inl (Or.inl
            (bounded.trans (Nat.add_le_add clock (Nat.le_max_right _ _)))))
        · exact Or.inl saturated
      zwp_armed := fun _ _ _ _ => ⟨fun _ => Or.inl ready, fun _ => Or.inl ready⟩
      fin_queued_progress := fun _ _ => Or.inl ready
      fin_queued_ready := fun _ _ _ _ _ => ready
      unsent_progress := fun _ _ _ _ _ => Or.inl ready
      pending_reset_tracked := fun _ => owes }
  intro idx rx active received needs unanswered
  obtain ⟨previousRx, previousNeed, previousUnanswered⟩ := ackHistory idx rx received needs unanswered
  have oldLive : r.state ≠ .Closed := by rw [← state]; exact active.2.1
  obtain ⟨closed, listen, syn, ack⟩ := before.ack_deadline_armed i r inc idx rx
    (TcpLayerTopFrameHost.active_before step oldLive) previousRx previousNeed previousUnanswered
  rw [state]
  refine ⟨closed, listen, syn, ?_⟩
  rcases ack with ⟨oldOwed, _⟩ | ⟨oldOwed, _, _⟩ | ⟨finite, deadline⟩
  · exact Or.inl ⟨keptAck oldOwed, owes⟩
  · exact Or.inl ⟨keptAck oldOwed, owes⟩
  rcases handled with timer | newlyOwed
  · exact Or.inr (Or.inr ⟨timer ▸ finite, timer ▸ deadline⟩)
  · exact Or.inl ⟨newlyOwed, owes⟩


/-- The timed incarnation histories after adding a selected row's suffix. -/
def TickRowRecordsAfter (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (changed : Nat) (clock : U64) (es : List (CallsEv Msg)) : Prop :=
  TcpTopRel mem laws config key s' (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key).At clock.val es ∧
    (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ es) ∧
      NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
      (∀ n, n ≠ changed → cs' n = cs n) ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l es clock.val clock.val

/-- The event suffix and incarnation histories after a due row iteration. -/
def TickRowRecords (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (changed : Nat) (clock : U64) : Prop :=
  ∃ es, TickRowRecordsAfter laws config key s' cs l h changed clock es

/-- The tick's retransmission timer is due with nothing outstanding and no
ECN hold: the native tick runs `retransmit_timeout` on a waiting deferred
first send (its R2 check or its waiting backoff). -/
def TickDeferredDue {B E : Type} (r : conn.Conn B E) (now : U64) : Prop :=
  ¬ TcpLayerTopTimersTickReturnRun.TwDue r now ∧
  (r.timers.wake.val ≤ now.val ∧ r.timers.wake.val < seq.FAR.val) ∧
  TcpLayerTopTimersTickCalmIdle.IdleNoClose r now ∧
  (r.timers.retransmit.val ≤ now.val ∧ r.timers.retransmit.val < seq.FAR.val) ∧
  ¬ r.send.una.val < r.send.max.val ∧ r.ecn.timer_hold = false

/-- The native pacing timer is due while the retained first handoff waits. -/
def TickHeldDeferred {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  TcpLayerTopTimersTickEcnShape.TickEcnRelease row now ∧ row.retrans.first_handoff = .Deferred

/-- The retained deadline is itself reached as the native pacing hold releases. -/
def DeferredDeadlineDue {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  row.retrans.retry_since.val + row.rtt.rto.val ≤ now.val ∧
  row.retrans.retry_since.val + row.rtt.rto.val < seq.FAR.val

/-- A selected native timer branch updates its slot and the timed host records. -/
def SelectedTickReceipt (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (guard : conn.Conn Bf Rn → U64 → Prop)
    (events : Option (List (CallsEv Msg) → Prop) := none) : Prop :=
  ∀ (s s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (i : Usize) (r : conn.Conn Bf Rn) (closed : Bool),
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i r → guard r s.clock →
    Tcp.tick_row_for_take mem s i s.clock = ok (closed, s') →
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
      match events with
      | none => TickRowRecords laws config key s' cs l h (slotRecordId i r) s.clock
      | some allowed => ∃ es, allowed es ∧ TickRowRecordsAfter laws config key s' cs l h
          (slotRecordId i r) s.clock es

/-- Waiting handoffs run the ordinary retry or release ECN pacing. When
pacing releases, the restored deadline determines whether the retry runs now. -/
structure TickDeferredReceipt (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) : Prop where
  unheld : SelectedTickReceipt laws config key TickDeferredDue
  heldFuture : SelectedTickReceipt laws config key
    (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
    (some fun es => ∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ es)
  heldExpiry : SelectedTickReceipt laws config key
    (fun row now => TickHeldDeferred row now ∧ DeferredDeadlineDue row now)

/-- What the row tick of slot `i` at `clk` reads from the selected record, in
the branch that reads it: an ordinary backoff reads the resend range and
the counted retry history of the last connection log; an R2 close or return
reads the selected SYN retry and the counted R2 history of every matching
log; the legacy ECN release with no retained handoff reads that the log has
no RTO position. -/
def TickRecordInputs (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cs : Nat → List (Inc Msg)) (i : Usize)
    (r : conn.Conn Bf Rn) (clk : U64) : Prop :=
  (TickRtoBackoff r clk → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
    TimerResentRange r inc ∧ BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc r clk) ∧
  (RtoR2Hit r clk → TcpLayerTopTimersTickReturnListenStep.SynRetryMatches (cs := cs) i r ∧
    ∀ l, TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l i r clk) ∧
  (TcpLayerTopTimersTickEcnShape.TickEcnRelease r clk → r.retrans.first_handoff = .None → ∀ inc,
    (cs (slotRecordId i r)).getLast? = some inc →
      earliestRtoPosition inc.agreed (entries inc.log) = none) ∧
  (TcpLayerTopTimersTickEcnShape.TickEcnRelease r clk → r.retrans.first_handoff = .None →
    TcpLayerTopRowReads.IssGuard r ∧ TcpLayerTopRowReads.FinPastIss r)

/-- The inputs read only the slot's own record. -/
theorem TickRecordInputs.of_same {cs cs' : Nat → List (Inc Msg)} {i : Usize}
    {r : conn.Conn Bf Rn} {clk : U64}
    (same : cs' (slotRecordId i r) = cs (slotRecordId i r))
    (inputs : TickRecordInputs laws config key cs i r clk) :
    TickRecordInputs laws config key cs' i r clk := by
  obtain ⟨backoff, r2, release⟩ := inputs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro branch init inc latest
    exact backoff branch init inc (same ▸ latest)
  · intro hit
    obtain ⟨syn, counted⟩ := r2 hit
    refine ⟨?_, counted⟩
    intro inc latest
    exact syn inc (same ▸ latest)
  · intro held marker inc latest
    exact release.1 held marker inc (same ▸ latest)
  · exact release.2

/-- Selected-record inputs scoped to `cs` and guarded on R2 by `HasFourTuple ∧ una < max`. -/
def TickRecordInputsCs (_laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cs : Nat → List (Inc Msg)) (i : Usize)
    (r : conn.Conn Bf Rn) (clk : U64) : Prop :=
  (TickRtoBackoff r clk → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
    TimerResentRange r inc ∧ BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc r clk) ∧
  (HasFourTuple r.state → r.send.una.val < r.send.max.val → RtoR2Hit r clk →
    TcpLayerTopTimersTickReturnListenStep.SynRetryMatches (cs := cs) i r ∧
    TcpLayerTopTimersTickCloseR2.R2RetryMatchesCs cs i r clk) ∧
  (TcpLayerTopTimersTickEcnShape.TickEcnRelease r clk → r.retrans.first_handoff = .None → ∀ inc,
    (cs (slotRecordId i r)).getLast? = some inc →
      earliestRtoPosition inc.agreed (entries inc.log) = none) ∧
  (TcpLayerTopTimersTickEcnShape.TickEcnRelease r clk → r.retrans.first_handoff = .None →
    TcpLayerTopRowReads.IssGuard r ∧ TcpLayerTopRowReads.FinPastIss r)

/-- `TickRecordInputsCs` reads only the slot's own record. -/
theorem TickRecordInputsCs.of_same {cs cs' : Nat → List (Inc Msg)} {i : Usize}
    {r : conn.Conn Bf Rn} {clk : U64}
    (same : cs' (slotRecordId i r) = cs (slotRecordId i r))
    (inputs : TickRecordInputsCs laws config key cs i r clk) :
    TickRecordInputsCs laws config key cs' i r clk := by
  obtain ⟨backoff, r2, release⟩ := inputs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro branch init inc latest
    exact backoff branch init inc (same ▸ latest)
  · intro four out hit
    obtain ⟨syn, counted⟩ := r2 four out hit
    exact ⟨fun inc latest => syn inc (same ▸ latest),
      fun inc latest => counted inc (same ▸ latest)⟩
  · intro held marker inc latest
    exact release.1 held marker inc (same ▸ latest)
  · exact release.2

/-- Every legacy `TickRecordInputs` yields `TickRecordInputsCs` on a `RowsInv` slot. -/
theorem TickRecordInputs.toCs {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (l : List (CallsEv Msg)) {i : Usize} {r : conn.Conn Bf Rn} {clk : U64}
    (rows : RowsInv mem laws config key s cs l)
    (present : SlotSome mem s i r)
    (inputs : TickRecordInputs laws config key cs i r clk) :
    TickRecordInputsCs laws config key cs i r clk := by
  refine ⟨inputs.1, ?_, inputs.2.2.1, inputs.2.2.2⟩
  intro four _ hit
  refine ⟨(inputs.2.1 hit).1, fun inc last => ?_⟩
  have hft4 := (rows.slot_wf i r present).connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc0, last0, rmi0, _⟩ := hft4 four
  rw [last] at last0
  obtain rfl := Option.some.inj last0
  exact ((inputs.2.1 hit).2 l) inc rmi0

private theorem onTime_no_events (l : List (CallsEv Msg)) (t : Nat) :
    Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l [] t t := by
  intro recoverable
  simpa only [List.append_nil] using recoverable

/-- The actual tick alternatives in source order (`cs`-scoped `TickRecordInputsCs`). -/
private theorem tick_row_due_records_cs {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (due : TcpLayerTopTimersTickEarly.TickDue r s.clock)
    (inputs : TickRecordInputsCs laws config key cs i r s.clock)
    (deferred : TickDeferredReceipt laws config key) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecords laws config key s' cs l h (slotRecordId i r) s.clock := by
  have calmOut (calm : TcpLayerTopTimersTickCalm.TickCalm
      { r with now := if s.clock > r.now then s.clock else r.now } s.clock) :
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
      TickRowRecords laws config key s' cs l h (slotRecordId i r) s.clock := by
    obtain ⟨out, kept, newRows, newNotBefore, newDue⟩ :=
      TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records rel reads rows notBefore dueBefore
        rfl present due calm tick
    refine ⟨out, [], ?_, ?_, ?_, cs, ?_, ?_, ?_, ?_, (fun _ _ => rfl), onTime_no_events l _⟩
    · simpa only [List.append_nil] using kept
    · intro _ found
      cases found
    · intro _ found
      cases found
    · simpa only [List.append_nil] using reads
    · simpa only [List.append_nil] using newRows
    · simpa only [List.append_nil] using newNotBefore
    · simpa only [List.append_nil] using newDue
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv due
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i =
      ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead
    rw [readMut, TcpLayerScoreboard.ok_inj slotRead]
  obtain ⟨row, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  by_cases tw : TcpLayerTopTimersTickReturnRun.TwDue r s.clock
  · exact TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
      reads rows notBefore dueBefore rel rfl present (Or.inl tw) tick
  · have wake : r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val :=
      due.resolve_right tw
    by_cases idle : (r.user_timeout_at.val ≤ s.clock.val ∧ r.user_timeout_at.val < seq.FAR.val) ∨
        TcpLayerTopTimersTickRow.idleUtAtFar r s.clock
    · exact TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        reads rows notBefore dueBefore rel rfl present (Or.inr ⟨wake, tw, idle⟩) tick
    · have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose r s.clock :=
        ⟨fun x => idle (Or.inl x), fun x => idle (Or.inr x)⟩
      by_cases retransmit : r.timers.retransmit.val ≤ s.clock.val ∧
          r.timers.retransmit.val < seq.FAR.val
      · by_cases outstanding : r.send.una.val < r.send.max.val
        · by_cases hit : RtoR2Hit r s.clock
          · by_cases synReceived : r.state = .SynReceived
            · have returnDue : TcpLayerTopTimersTickReturnRun.ReturnDue r s.clock :=
                ⟨synReceived, wake, noIdle, retransmit, outstanding, hit⟩
              by_cases saved : r.reopen.from_tw = true ∧ r.reopen.saved.isSome = true
              · obtain ⟨out, es, kept, atNow, own, _, records⟩ :=
                  TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw_with_timing
                    rel reads rows notBefore dueBefore rfl present ⟨returnDue, saved⟩
                    (inputs.2.1 four outstanding hit).1 tick
                exact ⟨out, es, kept, atNow, own, records⟩
              · by_cases passive : r.opened = conn.Opened.Passive
                · obtain ⟨out, es, kept, atNow, own, _, records⟩ :=
                    TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_timing
                      rel reads rows notBefore dueBefore rfl present ⟨returnDue, saved, passive⟩
                      (inputs.2.1 four outstanding hit).1 tick
                  exact ⟨out, es, kept, atNow, own, records⟩
                · exact TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
                    reads rows notBefore dueBefore rel rfl present wake noIdle retransmit outstanding hit
                    (inputs.2.1 four outstanding hit).2
                    (by rintro ⟨_, savedOrPassive⟩; exact savedOrPassive.elim saved passive) tick
            · exact TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
                reads rows notBefore dueBefore rel rfl present wake noIdle retransmit outstanding hit
                (inputs.2.1 four outstanding hit).2
                (by rintro ⟨same, _⟩; exact synReceived same) tick
          · have branch : TickRtoBackoff r s.clock :=
              ⟨tw, wake, noIdle, retransmit, outstanding, hit⟩
            have wf := inv.slot_wf.connected
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              inc, latest, _, _⟩ := wf four
            obtain ⟨init, last⟩ := List.getLast?_eq_some_iff.mp latest
            obtain ⟨out, _, _, _, _, kept, atNow, own, _, timed, cs', postReads,
              postRows, postNotBefore, postDue, otherRecords⟩ :=
                tick_row_out_backoff rel reads rows notBefore dueBefore present mutable last
                  branch run tick (inputs.1 branch init inc last).1 (inputs.1 branch init inc last).2
            exact ⟨out, _, kept, atNow, own, cs', postReads, postRows,
              postNotBefore, postDue, otherRecords, timed⟩
        · by_cases held : r.ecn.timer_hold = true
          · have release : TcpLayerTopTimersTickEcnShape.TickEcnRelease r s.clock :=
                ⟨tw, wake, noIdle.1, retransmit, outstanding, held⟩
            cases marker : r.retrans.first_handoff with
            | None =>
              have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                r s.clock).trans run
              obtain ⟨out, es, kept, atNow, own, timed, _, cs', postReads,
                postRows, postNotBefore, postDue, otherRecords⟩ :=
                  TcpLayerTopTimersTickEcnRel.tick_row_out_ecn_release_with_records
                    rel reads rows notBefore dueBefore rfl present mutable release marker
                    (inputs.2.2.1 release marker) (inputs.2.2.2 release marker).1
                    (inputs.2.2.2 release marker).2 bumped tick
              exact ⟨out, es, kept, atNow, own, cs', postReads, postRows,
                postNotBefore, postDue, otherRecords, timed⟩
            | Deferred =>
              by_cases due : DeferredDeadlineDue r s.clock
              · exact deferred.heldExpiry s s' cs l h i r closed rel reads rows notBefore dueBefore present
                  ⟨⟨release, marker⟩, due⟩ tick
              · obtain ⟨out, es, _, records⟩ := deferred.heldFuture s s' cs l h i r closed rel reads rows
                  notBefore dueBefore present ⟨⟨release, marker⟩, due⟩ tick
                exact ⟨out, es, records⟩
          · have noHold : r.ecn.timer_hold = false := Bool.eq_false_iff.mpr held
            exact deferred.unheld s s' cs l h i r closed rel reads rows notBefore dueBefore present
              ⟨tw, wake, noIdle, retransmit, outstanding, noHold⟩ tick
      · apply calmOut
        change TcpLayerTopTimersTickCalm.TickCalm r s.clock
        exact ⟨tw, fun _ => ⟨noIdle.1, noIdle.2, retransmit⟩⟩

/-- The actual tick alternatives in source order. They read the selected
record as `TickRecordInputs` says. A saved TIME-WAIT return reads its path
history from the saved row invariant. -/
private theorem tick_row_due_records {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (due : TcpLayerTopTimersTickEarly.TickDue r s.clock)
    (inputs : TickRecordInputs laws config key cs i r s.clock)
    (deferred : TickDeferredReceipt laws config key) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecords laws config key s' cs l h (slotRecordId i r) s.clock :=
  tick_row_due_records_cs rel reads rows notBefore dueBefore present tick due
    (inputs.toCs l rows present) deferred

/-- An arrival first steps the host clock, then runs the selected due row's
native tick. Its returned state and log can be used for arrival redispatch:
the selected slot's state distinguishes a retained connection, a restored
listener or TIME-WAIT row, and a closed row. -/
theorem arrival_due_tick_records {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (due : TcpLayerTopTimersTickEarly.TickDue row (TcpLayerStepClock.effNow s now))
    (inputs : TickRecordInputs laws config key cs i row (TcpLayerStepClock.effNow s now))
    (deferred : TickDeferredReceipt laws config key) :
    let eff := TcpLayerStepClock.effNow s now
    let clocked := TcpLayerStepClock.stepped s now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed ∨
        (row.state = .SynReceived ∧ (current.state = .Listen ∨ current.state = .TimeWait))) ∧
      TcpTopRel mem laws config key after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' ∧
      RowsInv mem laws config key after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes key).Own e) ∧
      (tcpHostForm config.receive_bytes key).At eff.val (clockEvents ++ events) ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l
        (clockEvents ++ events) eff.val eff.val := by
  dsimp only
  let clocked := TcpLayerStepClock.stepped s now
  obtain ⟨step, rowsSame, clockSame, time, clockedRel, clockedReads, clockedRows,
    clockedNotBefore, clockedDue, atClock, timelyClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows notBefore dueBefore
  have clockedSlot : SlotSome mem clocked i row := by
    unfold SlotSome
    rw [show clocked.rows = s.rows from rowsSame]
    exact present
  have dueAtClock : TcpLayerTopTimersTickEarly.TickDue row clocked.clock := by
    rw [show clocked.clock = _ from clockSame]
    exact due
  have inv := slotInv_of_invs clockedRel.clock_inv clockedRel.host_queue
    clockedRows clockedNotBefore clockedDue clockedSlot
  obtain ⟨_, _, closed, after, _, _, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists clocked clocked.clock inv
      clockedSlot dueAtClock
  obtain ⟨out, events, kept, atTick, own, cs', keptReads, keptRows, keptNotBefore, keptDue,
    other, timelyTick⟩ := tick_row_due_records clockedRel clockedReads clockedRows
      clockedNotBefore clockedDue clockedSlot tick dueAtClock
      (by rw [show clocked.clock = _ from clockSame]; exact inputs) deferred
  obtain ⟨_, _, _, _, frame, _, current, currentSlot, isClosed, state⟩ := out
  rw [show clocked.clock = _ from clockSame] at tick atTick timelyTick
  rw [← time] at atClock timelyClock
  refine ⟨closed, after, current, events, cs', step, tick, frame, currentSlot, isClosed, state,
    ?_, ?_, ?_, ?_, ?_, other, own, ?_, ?_⟩
  · simpa only [List.append_assoc] using kept
  · simpa only [List.append_assoc] using keptReads
  · simpa only [List.append_assoc] using keptRows
  · simpa only [List.append_assoc] using keptNotBefore
  · simpa only [List.append_assoc] using keptDue
  · intro e member t timeOf
    rcases List.mem_append.mp member with before | after
    · exact atClock e before t timeOf
    · exact atTick e after t timeOf
  · intro recoverable
    simpa only [List.append_assoc] using timelyTick (timelyClock recoverable)

#print axioms arrival_due_tick_records

/-- Classify the actual per-row tick, including the early no-timer path. -/
theorem tick_row_out_dispatch {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (inputs : TickRecordInputs laws config key cs i r s.clock)
    (deferred : TickDeferredReceipt laws config key) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' := by
  by_cases due : TcpLayerTopTimersTickEarly.TickDue r s.clock
  · exact (tick_row_due_records rel reads rows notBefore dueBefore present tick due inputs
    deferred).1
  · exact TcpLayerTopTimersTickRelOut.tick_row_out_not_due rel rfl present due tick

/-- A due nondeferred offer (`cs`-scoped `TickRecordInputsCs`) hands the planner
the checked row writer, the untouched row frame, and the histories from the same
tick writeback. -/
theorem offer_after_tick_records_cs {s : Tcp M Bf Rn Rw Ow} {now : U64}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (wake : r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val)
    (ready : (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (inputs : TickRecordInputsCs laws config key cs i r s.clock)
    (deferred : TickDeferredReceipt laws config key) :
    ∃ ticked planned back,
      Tcp.offer_after_tick mem s i (TcpLayerStepClock.clockAt now) s.clock =
        TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned back ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut ticked.rows i = ok (some planned, back) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem s ticked i ∧
      TickRowRecords laws config key ticked cs l h (slotRecordId i r) s.clock := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  obtain ⟨_, _, _, ticked, native, read, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock inv present (Or.inl wake)
  obtain ⟨out, records⟩ :=
    tick_row_due_records_cs rel reads rows notBefore dueBefore present tick (Or.inl wake) inputs
      deferred
  obtain ⟨_, _, _, _, tickFrame, _, planned, plannedSlot, _, _⟩ := out
  have ⟨_, _, _, observed⟩ := plannedSlot
  obtain ⟨_, back, again, mutable⟩ := laws.rows.1 ticked.rows i
  rw [observed] at again
  cases TcpLayerScoreboard.ok_inj again
  exact ⟨ticked, planned, back,
    TcpLayerTopTimersProgress.offer_after_tick_of_row_tick mem laws.rows read (Or.inl wake) ready native
      tick mutable, plannedSlot, mutable, tickFrame, records⟩

/-- A due nondeferred offer hands the planner the checked row writer, the
untouched row frame, and the histories from the same tick writeback. -/
theorem offer_after_tick_records {s : Tcp M Bf Rn Rw Ow} {now : U64}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (wake : r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val)
    (ready : (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (inputs : TickRecordInputs laws config key cs i r s.clock)
    (deferred : TickDeferredReceipt laws config key) :
    ∃ ticked planned back,
      Tcp.offer_after_tick mem s i (TcpLayerStepClock.clockAt now) s.clock =
        TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned back ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut ticked.rows i = ok (some planned, back) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem s ticked i ∧
      TickRowRecords laws config key ticked cs l h (slotRecordId i r) s.clock :=
  offer_after_tick_records_cs rel reads rows notBefore dueBefore present wake ready
    (inputs.toCs l rows present) deferred

/-- The due branch of the public offer (`cs`-scoped `TickRecordInputsCs`) first
writes back the observed row, then advances the clock and hands the actual tick
writeback to the planner. -/
theorem offer_due_records_cs {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (wake : row.timers.wake.val ≤ (TcpLayerStepClock.effNow s now).val ∧
      row.timers.wake.val < seq.FAR.val)
    (ready : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (inputs : TickRecordInputsCs laws config key cs i row (TcpLayerStepClock.effNow s now))
    (deferred : TickDeferredReceipt laws config key) :
    let eff := TcpLayerStepClock.effNow s now
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ ticked planned planBack,
      Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned planBack ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut ticked.rows i = ok (some planned, planBack) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem { s with clock := eff } ticked i ∧
      TickRowRecords laws config key ticked cs (l ++ clockEvents) h (slotRecordId i row) eff ∧
      (tcpHostForm config.receive_bytes key).At t clockEvents ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l clockEvents t t := by
  dsimp only
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  obtain ⟨sameCount, writeReads⟩ := laws.rows.2.1 s.rows i row back mutable row
  obtain ⟨count, counted, inside, selected⟩ := present
  have sameRead (j : Usize) : mem.fictionet_corelayerRowsSelf_RowsConnInst.row written.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
    rw [writeReads j]
    split
    · rename_i same; simpa only [same] using selected.symm
    · rfl
  have observed : TcpLayerTopDataGeneralDefs.TcpObsEq mem written s := ⟨rfl, sameCount, sameRead⟩
  obtain ⟨writtenRel, writtenRows, writtenNotBefore, writtenDue⟩ :=
    TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records observed rel reads rows notBefore dueBefore
  let clocked := TcpLayerStepClock.stepped written now
  obtain ⟨_, rowsSame, clockSame, _, clockedRel, clockedReads, clockedRows, clockedNotBefore,
    clockedDue, atClock, timely⟩ := TcpLayerTopTimersReset.step_clock_rel_with_reads now
      writtenRel reads writtenRows writtenNotBefore writtenDue
  have clockedEq : clocked = { written with clock := TcpLayerStepClock.effNow s now } := by
    unfold clocked TcpLayerStepClock.stepped TcpLayerStepClock.effNow
    change (if TcpLayerStepClock.clockAt now > s.clock then { written with clock := TcpLayerStepClock.clockAt now } else written) =
      { written with clock := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock }
    split <;> rfl
  have clockedSlot : SlotSome mem clocked i row := by
    unfold SlotSome
    rw [show clocked.rows = written.rows from rowsSame, sameCount, sameRead i]
    exact ⟨count, counted, inside, selected⟩
  obtain ⟨ticked, planned, planBack, tail, slot, writer, frame, records⟩ :=
    offer_after_tick_records_cs (now := now) clockedRel clockedReads clockedRows clockedNotBefore
      clockedDue clockedSlot (by rw [clockSame]; exact wake) ready
      (by rw [clockSame]; exact inputs) deferred
  obtain ⟨selectedRow, writtenBack, rowRead, rowWrite⟩ := laws.rows.1 written.rows i
  rw [sameRead i, selected] at rowRead
  cases TcpLayerScoreboard.ok_inj rowRead
  have callAtClock : Tcp.offer_after_tick mem clocked i (TcpLayerStepClock.clockAt now) clocked.clock =
      Tcp.offer_after_tick mem written i (TcpLayerStepClock.clockAt now) (TcpLayerStepClock.effNow s now) := by
    rw [clockedEq]
    exact TcpLayerTopTimersProgress.offer_after_tick_clock_update mem now _ rowWrite
  have call := (TcpLayerTopTimersProgress.offer_of_due mem now mutable wake).trans
    (callAtClock.symm.trans tail)
  change TcpLayerTopTimersTickRelOut.TickFrame mem clocked ticked i at frame
  rw [clockedEq] at frame
  have originalFrame : TcpLayerTopTimersTickRelOut.TickFrame mem
      { s with clock := TcpLayerStepClock.effNow s now } ticked i :=
    { clock := frame.clock, key_eq := frame.key_eq, turn := frame.turn, owed := frame.owed,
      owed_start := frame.owed_start, owed_len := frame.owed_len, deferred_mask := frame.deferred_mask,
      deferred_at := frame.deferred_at, prepared := frame.prepared, built := frame.built,
      count := frame.count.trans sameCount, other := fun j different => (frame.other j different).trans (sameRead j) }
  rw [clockSame] at records
  exact ⟨ticked, planned, planBack, call, slot, writer, originalFrame, records, atClock, timely⟩

/-- The due branch of the public offer first writes back the observed row,
then advances the clock and hands the actual tick writeback to the planner. -/
theorem offer_due_records {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (wake : row.timers.wake.val ≤ (TcpLayerStepClock.effNow s now).val ∧
      row.timers.wake.val < seq.FAR.val)
    (ready : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (inputs : TickRecordInputs laws config key cs i row (TcpLayerStepClock.effNow s now))
    (deferred : TickDeferredReceipt laws config key) :
    let eff := TcpLayerStepClock.effNow s now
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ ticked planned planBack,
      Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned planBack ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut ticked.rows i = ok (some planned, planBack) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem { s with clock := eff } ticked i ∧
      TickRowRecords laws config key ticked cs (l ++ clockEvents) h (slotRecordId i row) eff ∧
      (tcpHostForm config.receive_bytes key).At t clockEvents ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l clockEvents t t :=
  offer_due_records_cs now rel reads rows notBefore dueBefore present mutable wake ready
    (inputs.toCs l rows present) deferred

private theorem tick_loop_due_run {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i count : Usize} {r : conn.Conn Bf Rn}
    (inv : SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed i r)
    (present : SlotSome mem s i r)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (due : TcpLayerTopTimersTickEarly.TickDue r s.clock) :
    ∃ next row back closed after, i + 1#usize = ok next ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some r, back) ∧
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock = ok row ∧
      Tcp.tick_row_for_take mem s i s.clock = ok (closed, after) ∧
      Tcp.tick_loop mem s s.clock count i = Tcp.tick_loop mem after s.clock count next := by
  have inside : i < count := by
    obtain ⟨actualCount, countEq, bound, _⟩ := present
    rw [counted] at countEq
    rw [TcpLayerScoreboard.ok_inj countEq]
    exact bound
  have room : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
  obtain ⟨next, advance, _⟩ := TcpLayerScoreboard.ok_of_spec
    (Usize.add_spec (x := i) (y := 1#usize) room)
  obtain ⟨row1, back, closed, after, native, read, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock inv present due
  exact ⟨next, row1, back, closed, after, advance, read, native, tick,
    (TcpLayerTopTimersTickHost.tick_loop_step_slot_spec s s.clock count i next r back
      inv inside read advance).2 row1 closed after due native tick⟩

/-- A due occupied iteration of the public tick loop produces the same
host events as the actual row tick before continuing at the next index. -/
theorem tick_loop_due_step {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i count : Usize} {r : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (due : TcpLayerTopTimersTickEarly.TickDue r s.clock)
    (inputs : TickRecordInputs laws config key cs i r s.clock)
    (deferred : TickDeferredReceipt laws config key) :
    ∃ next closed after, i + 1#usize = ok next ∧
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed after ∧
      Tcp.tick_loop mem s s.clock count i = Tcp.tick_loop mem after s.clock count next := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  obtain ⟨next, _, _, closed, after, advance, _, _, tick, loop⟩ :=
    tick_loop_due_run inv present counted due
  exact ⟨next, closed, after, advance,
    tick_row_out_dispatch rel reads rows notBefore dueBefore present tick inputs deferred,
    loop⟩


/-- The public tick loop runs ordinary backoff and continues at the next
index with its exact events and the histories of the other records. -/
theorem tick_loop_backoff_step {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i count : Usize} {r : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (last : cs (slotRecordId i r) = init ++ [inc])
    (branch : TickRtoBackoff r s.clock)
    (range : TimerResentRange r inc)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc r s.clock) :
    ∃ next row after, i + 1#usize = ok next ∧
      Tcp.tick_loop mem s s.clock count i = Tcp.tick_loop mem after s.clock count next ∧
      TickBackoffOut laws config key s after cs l h i r row inc := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  obtain ⟨next, row, _, _, after, advance, read, native, tick, loop⟩ :=
    tick_loop_due_run inv present counted (Or.inl branch.2.1)
  exact ⟨next, row, after, advance, loop,
    (tick_row_out_backoff rel reads rows notBefore dueBefore present read last branch native tick range
      retry).2⟩

/-- A completed loop owns its event suffix and preserves recoverability at
the host clock. -/
def TickLoopResult (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (h : List LayerEv) (count i : Usize) : Prop :=
  ∃ after es cs',
    Tcp.tick_loop mem s s.clock count i = ok after ∧
    after.clock = s.clock ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count after.rows = ok count ∧
    TcpTopRel mem laws config key after (l ++ es) h ∧
    (tcpHostForm config.receive_bytes key).At s.clock.val es ∧
    (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
    Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l es s.clock.val s.clock.val ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' ∧
    RowsInv mem laws config key after cs' (l ++ es) ∧
    NotBeforeInv mem laws after cs' (l ++ es) ∧ DueInv mem laws after cs' (l ++ es)

/-- The real loop handles empty, quiet and due rows in order, using the
retained histories for the later rows' retransmission evidence. -/
theorem tick_loop_records {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i count : Usize}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (ranges : ∀ j row, i.val ≤ j.val → SlotSome mem s j row →
      TickRecordInputs laws config key cs j row s.clock)
    (deferred : TickDeferredReceipt laws config key) :
    TickLoopResult laws config key s l h count i := by
  generalize remaining : count.val - i.val = n
  induction n using Nat.strong_induction_on generalizing s cs l i with
  | h n ih =>
    by_cases inside : i < count
    · have room : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨next, advance, nextValue⟩ := TcpLayerScoreboard.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) room)
      have nextEq : next.val = i.val + 1 := by simpa using nextValue
      have less : count.val - next.val < n := by
        have : i.val < count.val := inside
        omega
      have continueWith (middle : Tcp M Bf Rn Rw Ow) (events : List (CallsEv Msg))
          (histories : Nat → List (Inc Msg))
          (step : Tcp.tick_loop mem s s.clock count i = Tcp.tick_loop mem middle s.clock count next)
          (clock : middle.clock = s.clock)
          (countMiddle : mem.fictionet_corelayerRowsSelf_RowsConnInst.count middle.rows = ok count)
          (kept : TcpTopRel mem laws config key middle (l ++ events) h)
          (atNow : (tcpHostForm config.receive_bytes key).At s.clock.val events)
          (own : ∀ e ∈ events, (tcpHostForm config.receive_bytes key).Own e)
          (timed : Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l events
            s.clock.val s.clock.val)
          (readsMiddle : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ events)) histories)
          (rowsMiddle : RowsInv mem laws config key middle histories (l ++ events))
          (notBeforeMiddle : NotBeforeInv mem laws middle histories (l ++ events))
          (dueMiddle : DueInv mem laws middle histories (l ++ events))
          (later : ∀ j row, next.val ≤ j.val → SlotSome mem middle j row →
            TickRecordInputs laws config key histories j row middle.clock) :
          TickLoopResult laws config key s l h count i := by
        obtain ⟨after, more, cs', run, finalClock, finalCount, finalRel, finalAt, finalOwn,
          finalTimed, finalReads, finalRows, finalNotBefore, finalDue⟩ :=
            ih _ less (s := middle) (cs := histories) (l := l ++ events) (i := next)
              kept readsMiddle rowsMiddle notBeforeMiddle dueMiddle countMiddle later rfl
        rw [clock] at run finalAt finalTimed
        refine ⟨after, events ++ more, cs', step.trans run, finalClock.trans clock, finalCount,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [List.append_assoc] using finalRel
        · intro e member
          exact (List.mem_append.1 member).elim (atNow e) (finalAt e)
        · intro e member
          exact (List.mem_append.1 member).elim (own e) (finalOwn e)
        · intro recoverable
          simpa only [List.append_assoc] using finalTimed (timed recoverable)
        · simpa only [List.append_assoc] using finalReads
        · simpa only [List.append_assoc] using finalRows
        · simpa only [List.append_assoc] using finalNotBefore
        · simpa only [List.append_assoc] using finalDue
      obtain ⟨o, back, read, readMut⟩ := laws.rows.1 s.rows i
      have nilAt : (tcpHostForm config.receive_bytes key).At s.clock.val [] := by
        intro _ found
        cases found
      have nilOwn : ∀ e ∈ ([] : List (CallsEv Msg)), (tcpHostForm config.receive_bytes key).Own e := by
        intro _ found
        cases found
      cases o with
      | none =>
        apply continueWith s [] cs (TcpLayerTopTimersTickHost.tick_loop_step_empty laws s s.clock
          count i next back inside readMut advance) rfl counted
          (by simpa only [List.append_nil] using rel) nilAt nilOwn (onTime_no_events l _)
          (by simpa only [List.append_nil] using reads)
          (by simpa only [List.append_nil] using rows)
          (by simpa only [List.append_nil] using notBefore)
          (by simpa only [List.append_nil] using dueBefore)
        intro j row lo
        exact ranges j row (by omega)
      | some row =>
        have present : SlotSome mem s i row := ⟨count, counted, inside, read⟩
        by_cases due : TcpLayerTopTimersTickEarly.TickDue row s.clock
        · have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
          obtain ⟨next', _, _, closed, middle, advance', _, _, tick, iteration⟩ :=
            tick_loop_due_run inv present counted due
          have sameNext : next' = next := TcpLayerScoreboard.ok_inj (advance'.symm.trans advance)
          subst next'
          obtain ⟨out, events, kept, atNow, own, cs', reads', rows', notBefore', due', records, timed⟩ :=
            tick_row_due_records rel reads rows notBefore dueBefore present tick due
              (ranges i row (Nat.le_refl _) present) deferred
          obtain ⟨_, _, _, _, frame, _⟩ := out
          apply continueWith middle events cs' iteration frame.clock (frame.count.trans counted)
            kept atNow own timed reads' rows' notBefore' due'
          intro j later lo found
          have distinct : j ≠ i := fun eq => by subst j; omega
          have idNe : slotRecordId j later ≠ slotRecordId i row :=
            fun same => distinct (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
          rw [frame.clock]
          exact (ranges j later (by omega) ((frame.slotSome_iff_of_ne distinct).mp found)).of_same
            (records _ idNe)
        · obtain ⟨iteration, frame, kept, rows', notBefore', due'⟩ :=
            TcpLayerTopTimersTickHost.tick_loop_step_quiet rel reads rows notBefore dueBefore
              present inside advance due readMut
          apply continueWith { s with rows := back (some row) } [] cs iteration frame.clock
            (frame.count.trans counted) (by simpa only [List.append_nil] using kept) nilAt nilOwn
            (onTime_no_events l _) (by simpa only [List.append_nil] using reads)
            (by simpa only [List.append_nil] using rows')
            (by simpa only [List.append_nil] using notBefore')
            (by simpa only [List.append_nil] using due')
          intro j later lo found
          have distinct : j ≠ i := fun eq => by subst j; omega
          have old : SlotSome mem s j later := by
            unfold SlotSome at found
            rwa [frame.count, frame.other j distinct] at found
          rw [frame.clock]
          exact ranges j later (by omega) old
    · refine ⟨s, [], cs, TcpLayerTopTimersTickHost.tick_loop_done mem s s.clock count i inside,
        rfl, counted, ?_, ?_, ?_, onTime_no_events l _, ?_, ?_, ?_, ?_⟩
      · simpa only [List.append_nil] using rel
      · intro _ found
        cases found
      · intro _ found
        cases found
      · simpa only [List.append_nil] using reads
      · simpa only [List.append_nil] using rows
      · simpa only [List.append_nil] using notBefore
      · simpa only [List.append_nil] using dueBefore

/-- The public tick invokes the verified loop at the clock returned by
its actual clock step, starting at the first slot. -/
theorem tick_records_at_clocked {s clocked : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now effective : U64} {count : Usize}
    (step : Tcp.step_clock mem s now = ok (effective, clocked))
    (clock : clocked.clock = effective)
    (rel : TcpTopRel mem laws config key clocked l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key clocked cs l)
    (notBefore : NotBeforeInv mem laws clocked cs l) (due : DueInv mem laws clocked cs l)
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count clocked.rows = ok count)
    (ranges : ∀ j row, SlotSome mem clocked j row →
      TickRecordInputs laws config key cs j row clocked.clock)
    (deferred : TickDeferredReceipt laws config key) :
    Tcp.tick mem s now = Tcp.tick_loop mem clocked clocked.clock count 0#usize ∧
      TickLoopResult laws config key clocked l h count 0#usize := by
  constructor
  · rw [Tcp.tick, step, bind_ok]
    simp only [uncurry_apply_pair, counted, bind_ok, clock]
  · exact tick_loop_records rel reads rows notBefore due counted
      (fun j row _ present => ranges j row present) deferred

/-- The public tick composes the actual clock step and row loop. The
combined event suffix preserves recoverability at the effective clock. -/
theorem tick_records {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (ranges : ∀ i row, SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (TcpLayerStepClock.effNow s now))
    (deferred : TickDeferredReceipt laws config key) :
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ after events cs',
      Tcp.tick mem s now = ok after ∧ after.clock.val = t ∧
      TcpTopRel mem laws config key after (l ++ clockEvents ++ events) h ∧
      (tcpHostForm config.receive_bytes key).At t (clockEvents ++ events) ∧
      (∀ e ∈ clockEvents ++ events, (tcpHostForm config.receive_bytes key).Own e) ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l (clockEvents ++ events) t t ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ clockEvents ++ events)) cs' ∧
      RowsInv mem laws config key after cs' (l ++ clockEvents ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ clockEvents ++ events) ∧
      DueInv mem laws after cs' (l ++ clockEvents ++ events) := by
  dsimp only
  obtain ⟨step, sameRows, clock, effective, kept, nextReads, nextRows,
    nextNotBefore, nextDue, clockAt, clockTimed⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows notBefore due
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have countClocked : mem.fictionet_corelayerRowsSelf_RowsConnInst.count
      (TcpLayerStepClock.stepped s now).rows = ok count := by
    rw [sameRows]
    exact counted
  obtain ⟨eq, after, events, cs', run, afterClock, _, related, eventsAt, own, eventsTimed, finalReads,
    finalRows, finalNotBefore, finalDue⟩ :=
      tick_records_at_clocked step clock kept nextReads nextRows nextNotBefore nextDue countClocked
        (by
          intro i row slot
          rw [clock]
          unfold SlotSome at slot
          rw [sameRows] at slot
          exact ranges i row slot) deferred
  have clockValue := congrArg (fun c : U64 => c.val) clock
  rw [clockValue, effective] at eventsAt eventsTimed
  refine ⟨after, events, cs', eq.trans run, ?_, related, ?_, ?_, ?_,
    finalReads, finalRows, finalNotBefore, finalDue⟩
  · rw [afterClock, clockValue, effective]
  · intro e found
    exact (List.mem_append.1 found).elim (clockAt e) (eventsAt e)
  · intro e found
    rcases List.mem_append.1 found with clockEvent | event
    · split at clockEvent
      · obtain rfl := List.mem_singleton.1 clockEvent
        exact ⟨rfl, rfl⟩
      · cases clockEvent
    · exact own e event
  · intro recoverable
    simpa only [List.append_assoc] using eventsTimed (clockTimed recoverable)

#print axioms tick_records
#print axioms tick_records_at_clocked
#print axioms tick_loop_records
#print axioms offer_after_tick_records_cs
#print axioms offer_after_tick_records
#print axioms offer_due_records_cs
#print axioms offer_due_records

#print axioms tick_loop_backoff_step

#print axioms tick_loop_due_step

#print axioms tick_row_out_dispatch

end

#print axioms timer_resent_range_backoff
#print axioms flightSize_of_row
#print axioms resent_by_timer_of_range
#print axioms outstanding_pos_of_row
#print axioms timer_resent_range_received
#print axioms timer_resent_position_sent
#print axioms rto_cong_cond
#print axioms rto_cwnd_valid
#print axioms rto_backoff_ok
#print axioms resentByTimerSync_backoff
#print axioms backoff_log_kept
#print axioms listen_sync_backoff
#print axioms ack_timer_unacked_backoff
#print axioms alive_sync_backoff
#print axioms ack_allowance_sync_backoff
#print axioms owed_sync_backoff
#print axioms karn_sync_backoff
#print axioms retrans_timer_ge_lastSend_backoff
#print axioms rto_sync_backoff
#print axioms ecn_sync_backoff
#print axioms retrans_sync_backoff
#print axioms row_matches_backoff
#print axioms backoff_reports
#print axioms host_reads_backoff
#print axioms twAnchor_cw
#print axioms ack_deadline_backoff
#print axioms idle_bounds_backoff
#print axioms slot_wf_backoff
#print axioms backoff_timer_bounds
#print axioms slot_step_backoff
#print axioms slot_inv_backoff
#print axioms tick_row_out_backoff
#print axioms changed_due_backoff

end TcpLayerTopTimersTickRtoOk
