import TcpLayer.Inv.TopInv.RtoFloor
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
import TcpLayer.Effect.Alive.UserTimeoutAfterExpiry
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransSyncBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.Tag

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoOk

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv toHostLog_closeEvs)
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet

theorem backoff_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool)
    (started : phase inc.agreed inc.proto ≠ .start)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep)
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    let es := TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep
    ∀ o ∈ backoffKept, o.Kept deviceMtu nm l inc (l ++ es.map (closeEv nm inc.pair)) (es.map Ev.entry) := by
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
    · rfl
    · show probeLatched inc.agreed (inc.proto ++ [.cwndReduced t]) =
        probeLatched inc.agreed inc.proto
      exact probeLatched_snoc_of _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h)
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
  case obl => exact fun _ => (by exact_flag obligations)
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
  case released =>
    simp only [TcpLayerLogReleased.releasedIn_eq_lastCall, hentries, es, lastCall_backoff]
  case syns =>
    simp only [ourSyns_cw, peerSyns_cw, peerSyn_cw, passiveOpen_cw, crossingSyns_cw,
      crossingOptionsSettled_cw, established_cw, and_self]
  case stateFlags =>
    simp only [timeWait_cw, closing_cw, lastAck_cw, ourFinAcked_cw, and_self]
  case snd =>
    refine ⟨sndState_cw _ _ _ _, ourFinSeq_cw _ _ _, sentBefore_cw _ _ _ _,
      ackedStreamOffset_cw _ _ _ _, ?_⟩
    unfold cwOpt
    split
    · exact TcpLayerEdge.maxOfferedEdge_not_received (fun _ h => nomatch h)
    · rfl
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

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}

/-- **The connection log with an RTO backoff** is correct for its pair and owes
nothing. -/
theorem rto_backoff_ok {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {now : U64} (c' : congestion.Congestion)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm r inc) (hft : HasFourTuple r.state)
    (hntw : r.state ≠ .TimeWait)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hr2s : r.retrans.r2_syn_ms = conn.r2SynMs)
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
      c'.ssthresh.val = (if TcpLayerRetransmitTimeout.unaResent r then r.congestion.ssthresh.val
        else lossThresholdFor (cubicOn (entries inc.log)) (r.send.max.val - r.send.una.val)
          r.congestion.mss.val))
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (hok : inc.Ok cfgOf secret 0 tcpEndpointConfig offer handed)
    (ht : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ now.val) :
    (extendMany inc ((rtoEntries inc r c' now).map Ev.entry)).Ok cfgOf secret 0 tcpEndpointConfig offer handed ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ rtoEntries inc r c' now) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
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
      (entries (extendMany inc ((rtoEntries inc r c' now).map Ev.entry)).log) inc.start.isReopened offer handed
      ((inc.own ++ (rtoEntries inc r c' now).map Ev.entry).any Ev.isRebuilt)
    rw [extendMany_log, TcpLayerTopTimersTickRtoRmiLog.entries_append_map]
    exact h1.cookie_eq (TcpLayerCookie.any_isRebuilt_append (fun _ m => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; rfl)).symm

end

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickSlot

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The real backoff places the resend cursor at the first outstanding position. -/
theorem timer_resend_cursor_backoff
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row) : TimerResendCursor row := by
  obtain ⟨backoffValues, backoffRun⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have next := backoffRun.effects.next_send
  have fields := backoffRun.effects.host
  have unchanged := backoffRun.effects.preserved
  have una : row.send.una = r.send.una := unchanged .sendUna (by decide)
  have cursor : row.send.next = row.send.una := by
    rw [una, next]
    split
    · rename_i same
      exact same.symm
    · rfl
  refine fun timeout => ⟨.inl (fields.resend_none.resolve_right (fun first => by
    rw [first.2] at timeout; cases timeout)), fun _ => ?_, fun _ => ?_⟩
  · exact Nat.le_of_eq (congrArg UScalar.val (fields.rxt_una.trans (una.symm.trans cursor.symm)))
  · rw [cursor]
    exact (Nat.le_succ _).trans (Nat.le_max_left _ _)

#print axioms timer_resend_cursor_backoff

/-- A timeout event adds no receive to the existing ACK obligations. The
unchanged timer still covers them, or the row has taken the ACK into its plan. -/
theorem ack_deadline_backoff {cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc after : Inc Msg}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i r) (active : ActiveAt deviceMtu laws cs l i r inc)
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
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row) :
    (row.user_timeout_at ≠ seq.FAR → row.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple row.state ∧
      (TcpEffect.undelivered row = true ∨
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
  obtain ⟨backoffValues, backoffRun⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have four := backoffRun.four_tuple
  have idle := backoffRun.idle.kept
  have owed := backoffRun.idle.keep_alive_owed
  have halfOpenSame := backoffRun.idle.halfOpen_same
  have fields := backoffRun.effects.host
  have kept := backoffRun.effects.preserved
  have bumped := TcpLayerTopTimersTickNow.slotInv_now_bump slot slot.row_now_le (le_refl clk.val)
  have ready := TcpLayerTopTimersTickCalmIdle.slotInv_owes_true bumped four
  have before := TcpLayerTopTimersTickCalmIdle.slotInv_idle_kept (deviceMtu := deviceMtu) ready four rfl rfl idle
  have idleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields idle
  have priorState := idleFields.state
  have sendKept := idleFields.send
  have beforeNow := idleFields.now
  have priorAnswered := idleFields.probe_answered
  have priorIdle := idleFields.idle
  have priorUserMs := idleFields.user_timeout_ms
  have priorKeepMs := idleFields.keep_alive_ms
  have state : row.state = backoffValues.idle_row.state :=
    (kept .state (by decide) : row.state = r.state).trans priorState.symm
  have una : row.send.una = backoffValues.idle_row.send.una :=
    (kept .sendUna (by decide) : row.send.una = r.send.una).trans (congrArg (·.una) sendKept).symm
  have iss : row.send.iss = backoffValues.idle_row.send.iss :=
    (kept .sendIss (by decide) : row.send.iss = r.send.iss).trans (congrArg (·.iss) sendKept).symm
  have maxSent : row.send.max = backoffValues.idle_row.send.max :=
    (kept .sendMax (by decide) : row.send.max = r.send.max).trans (congrArg (·.max) sendKept).symm
  have window : row.send.window = backoffValues.idle_row.send.window :=
    (kept .sendWindow (by decide) : row.send.window = r.send.window).trans (congrArg (·.window) sendKept).symm
  have idleEq : row.idle = backoffValues.idle_row.idle :=
    (kept .idle (by decide) : row.idle = r.idle).trans priorIdle.symm
  have userMs : row.user_timeout_ms = backoffValues.idle_row.user_timeout_ms :=
    (kept .userTimeoutMs (by decide) : row.user_timeout_ms = r.user_timeout_ms).trans
      priorUserMs.symm
  have keepMs : row.keep_alive_ms = backoffValues.idle_row.keep_alive_ms :=
    (kept .keepAliveMs (by decide) : row.keep_alive_ms = r.keep_alive_ms).trans
      priorKeepMs.symm
  have answered : row.probe_answered = backoffValues.idle_row.probe_answered :=
    (kept .probeAnswered (by decide) : row.probe_answered = r.probe_answered).trans priorAnswered.symm
  have clock : row.now = backoffValues.idle_row.now := fields.clock_eq.trans beforeNow.symm
  have outstanding : backoffValues.idle_row.send.una.val < backoffValues.idle_row.send.max.val := by
    rw [sendKept]
    exact branch.outstanding
  have probes : row.probes_unanswered = backoffValues.idle_row.probes_unanswered := by
    have probeKept : backoffValues.idle_row.probes_unanswered = r.probes_unanswered := by
      rcases idle with same | ⟨middle, _, same, rearmed⟩
      · rw [same]
      · rw [same]
        rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
    exact (kept .probesUnanswered (by decide) : row.probes_unanswered = r.probes_unanswered).trans
      probeKept.symm
  have since : TcpEffect.undeliveredSince row = TcpEffect.undeliveredSince backoffValues.idle_row := by
    unfold TcpEffect.undeliveredSince
    rw [show row.incarnation.send.window = _ from window, show row.incarnation.send.una = _ from una,
      show row.incarnation.send.iss = _ from iss,
      show row.incarnation.retrans.retry_since = r.incarnation.retrans.retry_since from kept .retrySince (by decide),
      show row.incarnation.retrans.probe_since = r.incarnation.retrans.probe_since from
        backoffRun.effects.probe_since,
      show backoffValues.idle_row.incarnation.retrans = r.incarnation.retrans from idleFields.retrans]
  have waiting : TcpEffect.undelivered row = true :=
    TcpEffect.undelivered_of_outstanding (by rw [una, maxSent]; exact outstanding)
  have waitingBefore : TcpEffect.undelivered backoffValues.idle_row = true :=
    TcpEffect.undelivered_of_outstanding outstanding
  have keepDeadline : keepAliveDeadline row = keepAliveDeadline backoffValues.idle_row := by
    have notEmpty : backoffValues.idle_row.send.max ≠ backoffValues.idle_row.send.una := by
      intro h
      rw [h] at outstanding
      exact (Nat.lt_irrefl _ outstanding)
    simp [keepAliveDeadline, keepMs, state, maxSent, una, owed, notEmpty]
  by_cases hrearm : TcpEffect.halfOpenPassive backoffValues.idle_row = true ∧ backoffValues.idle_row.idle = .On
  · obtain ⟨hka_far, hut_eq, hidle_eq⟩ := backoffRun.idle.rearmed hrearm
    have hst_sr : row.incarnation.state = .SynReceived :=
      state.trans ((TcpEffect.halfOpenPassive_iff backoffValues.idle_row).mp hrearm.1).1
    have hho_row : TcpEffect.halfOpenPassive row = true := halfOpenSame.trans hrearm.1
    have hrow_on : row.idle = .On := idleEq.trans hrearm.2
    have hfour_row : HasFourTuple row.state := by rw [state, priorState]; exact four
    have hiss_row : row.send.iss.val ≤ row.send.una.val := by
      rw [iss, una]
      exact (before.slot_wf.connected (by rw [priorState]; exact four)).iss_le_una
    have hut_val : row.user_timeout_at.val = userTimeoutDeadline row := by
      rw [hut_eq]
      exact TcpLayerTopTimersTickRow.userTimeoutAt_val_eq row (fun _ => hiss_row)
    have hka_val : row.keep_alive_at.val = keepAliveDeadline row := by
      rw [hka_far]; unfold keepAliveDeadline; simp [hst_sr]
    have hidle_min : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val := by
      rw [hidle_eq, hka_far]
      have hle := TcpLayerTopTimersTickRow.u64_val_le_far row.user_timeout_at
      omega
    have hut_valid : row.user_timeout_at ≠ seq.FAR → row.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple row.state ∧
        (TcpEffect.undelivered row = true ∨ (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val)) := by
      intro hne
      have hms : row.user_timeout_ms ≠ seq.FAR := by
        intro hfar
        apply hne; apply UScalar.eq_of_val_eq
        rw [hut_val]; unfold userTimeoutDeadline; simp [hfar]
      exact ⟨hms, hfour_row, Or.inl waiting⟩
    have hnot_zwp : row.user_timeout_at ≠ seq.FAR →
        ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧ row.send.una ≠ row.send.iss) := by
      intro hne ⟨hw, hpa, hni⟩
      apply hne; apply UScalar.eq_of_val_eq
      rw [hut_val]; unfold userTimeoutDeadline
      have hsynF : (row.send.una == row.send.iss) = false := beq_false_of_ne hni
      simp [hst_sr, (hut_valid hne).1, hw, hpa, hsynF]
    have hret_dl := backoffRun.effects.retry_deadline
    have hrto_lo := backoffRun.effects.host.rto_lower
    have hclk_eq := backoffRun.effects.host.clock_eq
    have hleft : TcpEffect.resendLeft row = false := by
      refine TcpEffect.resendLeft_false ?_ (backoffRun.idle.unmarked hrearm)
      have next : row.send.next = _ := backoffRun.effects.next_send
      have unaRow : row.send.una = r.send.una := kept .sendUna (by decide)
      change row.send.next.val ≤ row.send.una.val
      rw [next, unaRow]
      split
      · rename_i atIss; rw [atIss]
      · exact le_refl _
    have hreads : TcpEffect.userTimeoutReads row = TcpEffect.userTimeoutReads r := by
      unfold TcpEffect.userTimeoutReads
      rw [show row.incarnation.state = r.incarnation.state from kept .state (by decide),
        show row.incarnation.opened = r.incarnation.opened from kept .opened (by decide),
        show row.incarnation.send.fin = r.incarnation.send.fin from kept .sendFin (by decide),
        show row.incarnation.send.window = r.incarnation.send.window from kept .sendWindow (by decide),
        show row.incarnation.send.una = r.incarnation.send.una from kept .sendUna (by decide),
        show row.incarnation.send.iss = r.incarnation.send.iss from kept .sendIss (by decide),
        show row.incarnation.send.max = r.incarnation.send.max from kept .sendMax (by decide),
        show row.incarnation.probe_answered = r.incarnation.probe_answered from kept .probeAnswered (by decide),
        show row.incarnation.retrans.retry_since = r.incarnation.retrans.retry_since from
          kept .retrySince (by decide),
        show row.incarnation.retrans.probe_since = r.incarnation.retrans.probe_since from
          backoffRun.effects.probe_since,
        show row.incarnation.retrans.first_handoff = r.incarnation.retrans.first_handoff from fields.handoff_eq,
        show row.settings.user_timeout_ms = r.settings.user_timeout_ms from kept .userTimeoutMs (by decide)]
    have hut_r : r.user_timeout_at.val = (TcpEffect.userTimeoutAt r).val := by
      rw [TcpLayerTopTimersTickRow.userTimeoutAt_val_eq r (fun _ => (slot.slot_wf.connected four).iss_le_una)]
      exact (slot.idle_deadlines_exact.2.2.2.1 (priorIdle.symm.trans hrearm.2)).2
    have hahead : (TcpEffect.userTimeoutAt r).val < seq.FAR.val → clk.val < (TcpEffect.userTimeoutAt r).val := by
      rw [← hut_r]
      exact fun finite => Nat.lt_of_not_le fun reached => branch.idle_kept.1 ⟨reached, finite⟩
    have hlater := TcpEffect.userTimeoutAt_after_expiry branch.retransmit_due hahead hho_row hreads
      (TcpEffect.undelivered_of_outstanding branch.outstanding)
      (by
        rw [show row.incarnation.retrans.retransmissions = rtoExpiryCount r from fields.counted_expiry]
        exact TcpLayerTopTimersTickRto.rtoExpiryCount_same_or_next r)
      hleft (fun finite => by
        change row.timers.retransmit.val < seq.FAR.val at finite
        change clk.val < row.timers.retransmit.val
        omega)
    obtain ⟨_, e2, _, _, -⟩ := before.idle_deadlines_exact
    refine ⟨hut_valid, (fun hid_ne => ?_), hidle_min, (by simpa only [keepMs, owed] using e2),
      (fun hoff => by rw [hrow_on] at hoff; cases hoff), (fun _ => ⟨hka_val, hut_val⟩), (fun _ hm => ?_)⟩
    · have hut_ne : row.user_timeout_at ≠ seq.FAR := by rwa [← hidle_eq]
      have hlt_far : row.user_timeout_at.val < seq.FAR.val := by
        have hle := TcpLayerTopTimersTickRow.u64_val_le_far row.user_timeout_at
        have hne_v : row.user_timeout_at.val ≠ seq.FAR.val := fun he => hut_ne (UScalar.eq_of_val_eq he)
        omega
      have hnow_lt : clk.val < row.timers.idle.val := by
        rw [hidle_eq, hut_eq]
        exact hlater (by rw [← hut_eq]; exact hlt_far)
      exact ⟨⟨hrow_on, Or.inr ⟨hut_ne, (hut_valid hut_ne).1, hfour_row, hnot_zwp hut_ne,
        Or.inl waiting⟩⟩, clk.val, by rw [hclk_eq], hnow_lt⟩
    · rw [maxSent, una] at hm; rw [hm] at outstanding; exact absurd outstanding (Nat.lt_irrefl _)
  · obtain ⟨keepAt, userAt, timer⟩ := backoffRun.idle.unchanged hrearm
    obtain ⟨e1, e2, e3, e4, -⟩ := before.idle_deadlines_exact
    refine ⟨?_, ?_, ?_⟩
    · simpa only [userAt, userMs, state, waiting, waitingBefore, keepMs, probes] using before.user_timeout_valid
    · simpa only [IdleEligibleOrUserTimeoutActive, timer, clock, idleEq, keepAt, userAt, keepMs, userMs,
        owed, state, una, maxSent, waiting, waitingBefore, window, answered, iss, probes] using before.idle_positive_and_eligible
    · refine ⟨?_, ?_, ?_, fun hon => ?_, fun _ hm => ?_⟩
      · simpa only [timer, keepAt, userAt] using e1
      · simpa only [keepMs, owed] using e2
      · simpa only [idleEq, keepAt, userAt, owed] using e3
      · have hho_f : TcpEffect.halfOpenPassive backoffValues.idle_row = false := by
          cases hho : TcpEffect.halfOpenPassive backoffValues.idle_row with
          | false => rfl
          | true => exact absurd ⟨hho, idleEq.symm.trans hon⟩ hrearm
        have hho_r : TcpEffect.halfOpenPassive row = false := halfOpenSame.trans hho_f
        have userDeadline : userTimeoutDeadline row = userTimeoutDeadline backoffValues.idle_row := by
          simp only [userTimeoutDeadline, userMs, state, una, iss, window, answered, waiting, waitingBefore,
            since, hho_r, hho_f, Bool.false_eq_true, ↓reduceIte]
        simpa only [keepAt, userAt, keepDeadline, userDeadline] using e4 (idleEq.symm.trans hon)
      · rw [maxSent, una] at hm
        rw [hm] at outstanding
        exact absurd outstanding (Nat.lt_irrefl _)

/-- An ordinary backoff keeps the row's settings and its TIME-WAIT-at-FAR mark:
neither the idle step nor the expiry's backoff writes them. -/
theorem backoff_kept {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row) :
    row.settings = r.settings ∧ row.incarnation.tw_at_far = r.incarnation.tw_at_far := by
  obtain ⟨backoffValues, backoffRun⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have four := backoffRun.four_tuple
  have idle := backoffRun.idle.kept
  have timeout := backoffRun.retransmit_run
  have shape := backoffRun.result_row
  have outstanding := branch.outstanding
  have noR2 := branch.r2_not_hit
  have live := slot.slot_wf.connected
  obtain ⟨_, _, _, _, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _, _, a26, _⟩ :=
    live four
  have keptIdleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields idle
  have keptI : backoffValues.idle_row.settings = r.settings ∧
      backoffValues.idle_row.incarnation.tw_at_far = r.incarnation.tw_at_far := by
    rcases idle with same | ⟨r1, _, same, rearmed⟩
    · rw [same]
      exact ⟨rfl, rfl⟩
    · rw [same]
      rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl⟩
  have flight : backoffValues.idle_row.send.una.val < backoffValues.idle_row.send.max.val := by rw [keptIdleFields.send]; exact outstanding
  obtain ⟨rtoRow, rtoRun, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    _ _ _ _ backoffValues.idle_row clk (Nat.le_of_lt flight)
      (by rw [keptIdleFields.send]; exact span_of_room a6)
      (by rw [keptIdleFields.congestion]; exact a26.1)
    (by rw [keptIdleFields.rtt_config]; exact slot.rtt_min_floor.2) (by rw [keptIdleFields.rtt_config]; exact a17)
    (by rw [keptIdleFields.rtt]; exact a18)
    (by rw [keptIdleFields.rtt]; exact a19) (by rw [keptIdleFields.rtt]; exact a20)
  have same : backoffValues.retransmit_row = rtoRow := TcpLayerScoreboard.ok_inj (timeout.symm.trans rtoRun)
  have noR2I : ¬ RtoR2Hit backoffValues.idle_row clk := fun hit => noR2 ((rtoR2Hit_idleKept idle).mp hit)
  rcases backoff noR2I with ⟨waiting, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, rowEq, _⟩
  · rw [waiting] at flight
    exact (Nat.lt_irrefl _ flight).elim
  · have hho_f : ∀ {α : Type} (f : conn.Conn Bf Rn → α),
        (∀ y, f (TcpEffect.armed y) = f y) →
        ∀ y, f (TcpLayerTopTimersTickRto.halfOpenArmed y) = f y := fun f hf y => by
      unfold TcpLayerTopTimersTickRto.halfOpenArmed
      split_ifs
      · exact hf y
      · rfl
    rw [shape, same, rowEq, ← keptI.1, ← keptI.2]
    exact ⟨(hho_f (fun x => x.settings) (fun _ => rfl) _).trans
      (ite_apply_eq (fun x : conn.Conn Bf Rn => x.settings) rfl rfl),
      (hho_f (fun x => x.incarnation.tw_at_far) (fun _ => rfl) _).trans
      (ite_apply_eq (fun x : conn.Conn Bf Rn => x.incarnation.tw_at_far) rfl rfl)⟩

/-- Both timers on the live backoff have a valid arming time. A persist
deadline installed at the current clock is positive because a previously
armed retransmission timer has just expired. -/
theorem backoff_timer_bounds {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i r)
    (active : ActiveAt deviceMtu laws cs l i r inc)
    (branch : TickRtoBackoff r clk) (fields : BackoffHostFields r row clk)
    (deadline : row.timers.retransmit.val = min (clk.val + row.rtt.rto.val) seq.FAR.val)
    (next : row.send.next = (if r.send.una = r.send.iss then r.send.iss else r.send.una))
    (una : row.send.una = r.send.una) (low : r.send.una.val ≤ r.send.next.val) (max : row.send.max = r.send.max) (fin : row.send.fin = r.send.fin)
    (buffer : row.send_buffer = r.send_buffer) :
    (row.timers.retransmit ≠ seq.FAR → ∃ t, t ≤ row.now.val ∧
      min (t + rtoFloorOf row) seq.FAR.val ≤ row.timers.retransmit.val) ∧
    (row.timers.persist ≠ seq.FAR → ∃ t, t ≤ row.now.val ∧
      min (t + 1) seq.FAR.val ≤ row.timers.persist.val) ∧
    PersistWake clk row := by
  refine ⟨fun _ => ⟨clk.val, ?_, ?_⟩, ?_, ?_⟩
  · rw [fields.clock_eq]
  · have floor := rtoFloorOf_le row
    rw [Nat.max_eq_right fields.rto_lower] at floor
    rw [deadline]
    exact min_le_min_right _ (Nat.add_le_add_left floor _)
  · intro finite
    obtain ⟨due, beforeFar⟩ := branch.retransmit_due
    rcases fields.persist_eq with far | ⟨current, -⟩ | old
    · exact (finite far).elim
    · have oldFinite : r.timers.retransmit ≠ seq.FAR := by
        intro far
        rw [far] at beforeFar
        exact (Nat.lt_irrefl _ beforeFar)
      obtain ⟨t, _, armed⟩ := slot.rto_floor inc active oldFinite
      have unclipped : t + rtoFloorOf r ≤ seq.FAR.val := by
        by_contra outside
        rw [Nat.min_eq_right (by omega)] at armed
        omega
      rw [Nat.min_eq_left unclipped] at armed
      have rtoFloor := le_rtoFloorOf r
      refine ⟨clk.val - 1, ?_, ?_⟩
      · rw [fields.clock_eq]; omega
      · rw [current]
        exact (Nat.min_le_left _ _).trans (by omega)
    · obtain ⟨t, armedAt, armed⟩ := slot.persist_floor inc active (fun far => finite (old.trans far))
      exact ⟨t, by rw [fields.clock_eq]; exact armedAt.trans slot.row_now_le, old ▸ armed⟩
  · intro finite
    have cursor : row.send.next = r.send.una := by rw [next]; split <;> simp_all
    rcases fields.persist_eq with far | ⟨current, -⟩ | old
    · exact (finite far).elim
    · exact .inr (current ▸ Nat.le_succ _)
    · refine (slot.persist_at_una inc active fun far => finite (old.trans far)).imp (fun rest => ⟨?_, ?_⟩) (old ▸ ·)
      · rw [max, una]; exact rest.1
      · exact rest.2.mono (by rw [buffer]) (by simp only [conn.Conn.send] at cursor una; rw [cursor, una]; omega) fin
          fun _ _ => (show row.send.next.val ≤ r.send.next.val by rw [cursor]; exact low).trans

/-- The arrival tick writes the live timeout result in its original slot
and extends just that slot's incarnation. -/
theorem slot_step_backoff {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {init : List (Inc Msg)}
    {clk : U64} {ro ao closed : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i r)
    (present : SlotSome mem s i r)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some r, back))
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
      TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l
        (es.map (closeEv nm inc.pair)) clk.val i r row init inc after := by
  dsimp only
  obtain ⟨backoffValues, backoffRun⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have four := backoffRun.four_tuple
  have fields := backoffRun.effects.host
  have unchanged := backoffRun.effects.preserved
  have state : row.state = r.state := unchanged .state (by decide)
  have live : row.state ≠ .Closed := by
    rw [state]
    intro closedState
    rw [closedState] at four
    exact four
  have oldLive : r.state ≠ .Closed := fun closedState => live (state.trans closedState)
  have matched := TcpLayerTopTimersTickNow.rmi_last_of_slot (inc := inc) slot oldLive (by rw [last]; simp)
  have due : (r.timers.wake.val ≤ clk.val ∧ r.timers.wake.val < seq.FAR.val) ∨
      (clk = seq.FAR ∧ r.incarnation.tw_at_far = true) := Or.inl branch.wake_due
  have actual : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk row := by
    simp only [TcpLayerTickRowForTake.TickRun, due, ↓reduceIte]
    rw [TcpLayerTopTimersTickHost.output_tick_bumped]
    exact run
  rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s i clk r row back read actual,
    show row.incarnation.state = _ from state] at tick
  obtain ⟨returned, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj tick)
  have closedResult : closed = false := by
    cases marked : TcpLayerTickRowForTake.stateClosed r.state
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

/-- The exact host suffix and preserved row histories of an ordinary backoff. -/
def TickBackoffOut (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (s s' : Tcp M Bf Rn Rw Ow)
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
  TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ suffix) h ∧
  (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val suffix ∧
  (∀ e ∈ suffix, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
  TcpLayerTopTimersTickRelOut.TickFrame mem s s' i ∧
  Machines.Calls.OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l suffix s.clock.val s.clock.val ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ suffix)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ suffix) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ suffix) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ suffix) ∧
      ∀ n, n ≠ slotRecordId i r → cs' n = cs n

/-- The timed incarnation histories after adding a selected row's suffix. -/
def TickRowRecordsAfter (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (changed : Nat) (clock : U64) (es : List (CallsEv Msg)) : Prop :=
  TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val es ∧
    (∀ e ∈ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
      (∀ n, n ≠ changed → cs' n = cs n) ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es clock.val clock.val

/-- The event suffix and incarnation histories after a due row iteration. -/
def TickRowRecords (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (changed : Nat) (clock : U64) : Prop :=
  ∃ es, TickRowRecordsAfter laws config key cookieKey deviceMtu s' cs l h changed clock es

/-- A selected native timer branch updates its slot and the timed host records. -/
def SelectedTickReceipt (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (guard : conn.Conn Bf Rn → U64 → Prop)
    (events : Option (List (CallsEv Msg) → Prop) := none) : Prop :=
  ∀ (s s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (i : Usize) (r : conn.Conn Bf Rn) (closed : Bool),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s i r → guard r s.clock →
    Tcp.tick_row_for_take mem s i s.clock = ok (closed, s') →
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h i r s.clock closed s' ∧
      match events with
      | none => TickRowRecords laws config key cookieKey deviceMtu s' cs l h (slotRecordId i r) s.clock
      | some allowed => ∃ es, allowed es ∧ TickRowRecordsAfter laws config key cookieKey deviceMtu s' cs l h
          (slotRecordId i r) s.clock es

/-- Waiting handoffs run the ordinary retry or release ECN pacing. When
pacing releases, the restored deadline determines whether the retry runs now. -/
structure TickDeferredReceipt (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop where
  unheld : SelectedTickReceipt laws config key cookieKey deviceMtu TickDeferredDue
  heldFuture : SelectedTickReceipt laws config key cookieKey deviceMtu
    (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
    (some fun es => ∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ es)
  heldExpiry : SelectedTickReceipt laws config key cookieKey deviceMtu
    (fun row now => TickHeldDeferred row now ∧ DeferredDeadlineDue row now)

/-- What the row tick of slot `i` at `clk` reads from the selected record, in
the branch that reads it: an ordinary backoff reads the resend range and
the counted retry history of the last connection log; an R2 close or return
reads the selected SYN retry and the counted R2 history of every matching
log; the legacy ECN release with no retained handoff reads that the log has
no RTO position. -/
def TickRecordInputs (deviceMtu : Aeneas.Std.U32) (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cs : Nat → List (Inc Msg)) (i : Usize)
    (r : conn.Conn Bf Rn) (clk : U64) : Prop :=
  (TickRtoBackoff r clk → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
    TimerResentRange r inc ∧ BackoffRetry (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc r clk) ∧
  (RtoR2Hit r clk → TcpLayerTopTimersTickReturnListenStep.SynRetryMatches (cs := cs) i r ∧
    ∀ l, TcpLayerTopTimersTickCloseR2.R2RetryMatches deviceMtu laws l i r clk) ∧
  (TcpLayerTopTimersTickEcnShape.TickEcnRelease r clk → r.retrans.first_handoff = .None → ∀ inc,
    (cs (slotRecordId i r)).getLast? = some inc →
      earliestRtoPosition inc.agreed (entries inc.log) = none) ∧
  (TcpLayerTopTimersTickEcnShape.TickEcnRelease r clk → r.retrans.first_handoff = .None →
    TcpLayerTopRowReads.IssGuard r ∧ TcpLayerTopRowReads.FinPastIss r) ∧
  (HasFourTuple r.state → ∀ inc, (cs (slotRecordId i r)).getLast? = some inc →
    TcpLayerTopTimersTickRow.WaitsAgree r inc)

/-- Selected-record inputs scoped to `cs` and guarded on R2 by `HasFourTuple ∧ una < max`. -/
def TickRecordInputsCs (deviceMtu : Aeneas.Std.U32) (_laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (_cookieKey : Option TcpCookieKey) (cs : Nat → List (Inc Msg)) (i : Usize)
    (r : conn.Conn Bf Rn) (clk : U64) : Prop :=
  (TickRtoBackoff r clk → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
    TimerResentRange r inc ∧ BackoffRetry (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc r clk) ∧
  (HasFourTuple r.state → r.send.una.val < r.send.max.val → RtoR2Hit r clk →
    TcpLayerTopTimersTickReturnListenStep.SynRetryMatches (cs := cs) i r ∧
    TcpLayerTopTimersTickCloseR2.R2RetryMatchesCs cs i r clk) ∧
  (TcpLayerTopTimersTickEcnShape.TickEcnRelease r clk → r.retrans.first_handoff = .None → ∀ inc,
    (cs (slotRecordId i r)).getLast? = some inc →
      earliestRtoPosition inc.agreed (entries inc.log) = none) ∧
  (TcpLayerTopTimersTickEcnShape.TickEcnRelease r clk → r.retrans.first_handoff = .None →
    TcpLayerTopRowReads.IssGuard r ∧ TcpLayerTopRowReads.FinPastIss r) ∧
  (HasFourTuple r.state → ∀ inc, (cs (slotRecordId i r)).getLast? = some inc →
    TcpLayerTopTimersTickRow.WaitsAgree r inc)

/-- Every legacy `TickRecordInputs` yields `TickRecordInputsCs` on a `RowsInv` slot. -/
theorem TickRecordInputs.toCs {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (l : List (CallsEv Msg)) {i : Usize} {r : conn.Conn Bf Rn} {clk : U64}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s i r)
    (inputs : TickRecordInputs deviceMtu laws config key cs i r clk) :
    TickRecordInputsCs deviceMtu laws config key cookieKey cs i r clk := by
  refine ⟨inputs.1, ?_, inputs.2.2.1, inputs.2.2.2.1, inputs.2.2.2.2⟩
  intro four _ hit
  refine ⟨(inputs.2.1 hit).1, fun inc last => ?_⟩
  have hft4 := (rows.slot_wf i r present).connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc0, last0, rmi0, _⟩ := hft4 four
  rw [last] at last0
  obtain rfl := Option.some.inj last0
  exact ((inputs.2.1 hit).2 l) inc rmi0

end

#print axioms rto_backoff_ok
#print axioms backoff_log_kept
#print axioms ack_deadline_backoff
#print axioms idle_bounds_backoff
#print axioms backoff_timer_bounds
#print axioms slot_step_backoff
end TcpLayerTopTimersTickRtoOk
