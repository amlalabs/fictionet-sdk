import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Next
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Due.Ecn
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.WindowProbesKept
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Log.KeepAliveNoSegment
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.SynExpiry

/-! # The log observers a lowering size refusal keeps

IP's refusal, the reduction and its congestion record are quiet: no send,
no arrival, no user call, no setting. Every log observer of the row match but the path
room and the pending obligations (which the step supplies) reads the same
on the extended log. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

/-- The observers the step keeps. -/
def sizeObservers : List TcpLayerTopFrame.Obs :=
  [.ackSince, .names, .obl, .pathRoom, .bytesSent, .phase, .owed, .syns,
    .stateFlags, .rxProc, .pfx, .settingsRead, .rcv, .sentAcks, .ts, .snd, .ackAllowance,
    .live, .streams, .rto, .calls, .released, .awaits, .listenCarried, .alive, .stall, .windowProbes,
    .newest]

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

theorem size_observers_kept {observer : TcpLayerTopFrame.Obs} {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {t L : Nat} {current : Option CongestionVars}
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc
      (sizeNext inc t L current))
    (started : observer = .listenCarried → phase inc.agreed inc.proto ≠ .start)
    (nextPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (sizeNext inc t L current).log) inc.start.isReopened
      ((sizeNext inc t L current).own.any Ev.isRebuilt))
    (nextRoom : ∀ event ∈ (sizeNext inc t L current).proto, ∀ time limit,
      (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
        fixedHeaderLen + 12 ≤ limit)
    (member : observer ∈ sizeObservers) :
    observer.KeptTo deviceMtu (slotRecordId at_ row) l inc (l ++ evs) (sizeNext inc t L current) := by
  let next := sizeNext inc t L current
  let pathEvent : Event := .pathMtuReduced t L
  have pathQuiet : TcpProtoSpec.Progress.Quiet pathEvent := ⟨rfl, rfl⟩
  let suffix := sizeSuffix t L current
  have entriesRead : entries next.log = entries inc.log ++ suffix := sizeNext_entries inc t L current
  have entriesSnoc : entries next.log =
      ((entries inc.log ++ [.sizeRefusal t L]) ++ [.wire pathEvent]) ++
        sizeCongestionTail t current :=
    sizeNext_entries_snoc inc t L current
  have protocolRead : next.proto = inc.proto ++ [pathEvent] := sizeNext_proto inc t L current
  have agreementRead : next.agreed = inc.agreed := rfl
  have suffixCases (entry : Entry Msg) (member : entry ∈ suffix) :
      entry = .sizeRefusal t L ∨ entry = .wire pathEvent ∨ ∃ record, entry = .congestion t record :=
    sizeSuffix_cases member
  have sameSettings (entry : Entry Msg) (member : entry ∈ suffix) :
      entry.setting = false := by
    rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
  have quietStall (entry : Entry Msg) (member : entry ∈ suffix) :
      TcpLayerTopTimersTickRtoRmiLog.StallQuiet entry := by
    rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      intros <;> simp only [ne_eq, pathEvent, Entry.wire.injEq, reduceCtorEq, not_false_eq_true]
  have nextSyns := sizeNext_syns inc t L current
  have peerSynRead := sizeNext_peerSyn inc t L current
  have settledRead := sizeNext_settled inc t L current
  have establishedRead := sizeNext_established inc t L current
  have phaseRead := sizeNext_phase inc t L current
  have endedRead := sizeNext_ended inc t L current
  have sndRead := sizeNext_snd inc t L current
  have rcvRead := sizeNext_rcv inc t L current
  have sentAcksRead := sizeNext_sentAcks inc t L current
  have repliesRead := sizeNext_replies inc t L current
  have allowanceRead := sizeNext_allowance inc t L current
  have receivesRead := sizeNext_rxs inc t L current
  simp only [sizeObservers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf]
    rw [entriesRead]
    exact fun old => readSinceAck_append (fun entry member => by
      rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;> rfl) old
  · intro nameRead old
    exact (TcpLayerTopFrameHost.names_after step nameRead).mpr old
  · exact fun _ => nextPending
  · exact fun _ => nextRoom
  · intro clock
    change bytesSent next.proto clock = bytesSent inc.proto clock
    rw [protocolRead]
    exact congrFun (TcpProtoSpec.Progress.bytesSent_quiet pathQuiet _) clock
  · exact phaseRead
  · exact repliesRead
  · refine ⟨nextSyns.1, nextSyns.2.1, peerSynRead, ?_,
      nextSyns.2.2, settledRead, establishedRead⟩
    unfold passiveOpen
    rw [peerSynRead]
  · change timeWait inc.agreed next.proto = _ ∧
      closing inc.agreed next.proto = _ ∧
      lastAck inc.agreed next.proto = _ ∧
      ourFinAcked inc.agreed next.proto = _
    rw [protocolRead]
    refine ⟨TcpProtoSpec.Progress.timeWait_quiet pathQuiet _ _, ?_,
      TcpProtoSpec.Progress.lastAck_quiet pathQuiet _ _,
      TcpProtoSpec.Progress.ourFinAcked_quiet pathQuiet _ _⟩
    unfold closing
    rw [TcpProtoSpec.Progress.activeClose_quiet pathQuiet,
      TcpProtoSpec.Progress.peerFinSeq_quiet pathQuiet,
      TcpProtoSpec.Progress.ourFinAcked_quiet pathQuiet]
  · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf, receivesRead, and_self]
  · exact ⟨suffix, entriesRead⟩
  · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf]
    rw [entriesRead]
    exact settingsReads_append_noSettings _ _ _ _ _ _ sameSettings
  · have octets : recvOctets next.agreed next.proto =
        recvOctets inc.agreed inc.proto := by
      rw [protocolRead]
      unfold recvOctets
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
      rfl
    refine ⟨rcvRead, ?_, ?_, ?_, ?_, ?_, octets⟩
    · rw [protocolRead]; exact TcpProtoSpec.Progress.peerFinSeq_quiet pathQuiet _ _
    · rw [protocolRead]
      unfold rcvUpOffset
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
      rfl
    · rw [protocolRead, agreementRead]
      unfold rcvdData
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append]
      simp [pathEvent]
    · unfold peerOctets
      rw [octets]
    · rw [protocolRead]
      unfold acceptedBytes
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
      rfl
  · refine ⟨rcvRead, fun n edge _ accepted => by
      simpa only [TcpLayerTopFrame.SentAcksOk, sentAcksRead] using accepted, fun window offered => ?_⟩
    rw [protocolRead]
    exact offered.quiet (by simp [pathEvent, Event.tx?, Event.rx?]) (by rw [← protocolRead]; exact rcvRead)
  · have stampRead := sizeNext_ts inc t L current
    simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf]
    rw [stampRead]
    exact ⟨id, fun stamp read => ⟨stamp, read, rfl, rfl, rfl, rfl⟩⟩
  · refine ⟨sndRead, ?_, ?_, ?_, ?_⟩
    · rw [protocolRead]; exact TcpProtoSpec.Progress.ourFinSeq_quiet pathQuiet _
    · intro number
      rw [protocolRead]
      unfold sentBefore sentOctets
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
      rfl
    · rw [protocolRead, agreementRead]
      have unchanged : sndStep inc.agreed (sndState inc.agreed inc.proto)
          (inc.proto, pathEvent) = sndState inc.agreed inc.proto := rfl
      have noAdvance : lt32 (sndState inc.agreed inc.proto).una
          (sndState inc.agreed inc.proto).una = false := by
        rw [TcpLayerArrive.lt32_nat]; simp
      unfold ackedStreamOffset
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change (if (sndState inc.agreed inc.proto).iss.isSome &&
          lt32 (sndState inc.agreed inc.proto).una
            (sndStep inc.agreed (sndState inc.agreed inc.proto)
              (inc.proto, pathEvent)).una then _ else _) = _
      simp only [unchanged, noAdvance, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · rw [protocolRead, agreementRead]
      exact TcpLayerEdge.maxOfferedEdge_not_received (fun _ h => nomatch h)
  · exact allowanceRead
  · have resetRead : awaitingRstClose next.proto = awaitingRstClose inc.proto := by
      rw [protocolRead]
      unfold awaitingRstClose lastRxTx
      rw [List.filter_append]
      simp [pathEvent]
    have abortRead : (entries next.log).any Entry.abortCall =
        (entries inc.log).any Entry.abortCall := by
      rw [entriesRead, List.any_append]
      cases current <;> simp [suffix, sizeSuffix, sizeTagEntries, sizeCongestionTail, Entry.abortCall]
    have openRead : (entries next.log).any Entry.openCall =
        (entries inc.log).any Entry.openCall := by
      rw [entriesRead, List.any_append]
      cases current <;> simp [suffix, sizeSuffix, sizeTagEntries, sizeCongestionTail, Entry.openCall]
    have receivesLive : connectionLive next.agreed (entries next.log)
        next.start.isReopened = connectionLive inc.agreed
          (entries inc.log) inc.start.isReopened := by
      change (((entries next.log).any Entry.openCall ||
          (next.start.isReopened && phase next.agreed next.proto != .start)) &&
          !ended next.proto) =
        (((entries inc.log).any Entry.openCall ||
          (inc.start.isReopened && phase inc.agreed inc.proto != .start)) &&
          !ended inc.proto)
      rw [openRead, phaseRead, endedRead]
      rfl
    refine ⟨fun active => endedRead.trans active, fun clear => resetRead.trans clear,
      fun _ => ?_, fun noAbort => abortRead.trans noAbort,
      fun active => receivesLive.trans active⟩
    rw [protocolRead]
    exact TcpProtoSpec.SendStream.pendingAbort_notSent _ pathEvent rfl
  · have stream : sendStream (entries next.log) = sendStream (entries inc.log) := by
      rw [entriesRead]
      unfold sendStream
      rw [List.filterMap_append]
      cases current <;> simp [suffix, sizeSuffix, sizeTagEntries, sizeCongestionTail]
    refine ⟨stream, congrArg List.length stream, ?_, ?_, ?_⟩
    · rw [entriesRead, agreementRead]
      have observed := (size_reduction_ecn_observers_input inc.agreed (entries inc.log)
        t L current).2.1
      simpa only [suffix, sizeSuffix, sizeTagEntries, sizeCongestionTail, List.append_assoc,
        List.cons_append, List.nil_append] using observed
    · rw [entriesRead]
      unfold receivedStream
      rw [List.filterMap_append]
      cases current <;> simp [suffix, sizeSuffix, sizeTagEntries, sizeCongestionTail]
    · rw [entriesSnoc]
      unfold urgentEndOffset
      cases current <;>
        simp only [sizeCongestionTail, Option.toList_none, Option.toList_some,
          List.map_cons, List.map_nil, List.append_nil]
      all_goals
        repeat rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc]
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  · have stepRto (log : List (Entry Msg)) :
        rtoAfter tcpEndpointConfig.rto inc.agreed (log ++ [.wire pathEvent]) =
          rtoAfter tcpEndpointConfig.rto inc.agreed log := by
      have same : established inc.agreed (proj (log ++ [.wire pathEvent])) =
          established inc.agreed (proj log) := by
        rw [TcpLayerTopDataRfc.proj_append]
        change established inc.agreed (proj log ++ [pathEvent]) = _
        unfold established
        rw [TcpProtoSpec.Progress.peerSyn_quiet pathQuiet,
          TcpProtoSpec.Progress.sndState_quiet pathQuiet]
      unfold rtoAfter
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      dsimp only [rtoStep, pathEvent]
      rw [same, Bool.and_assoc, Bool.and_not_self, Bool.and_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
    have kept : rtoAfter tcpEndpointConfig.rto (sizeNext inc t L current).agreed
        (entries (sizeNext inc t L current).log) = rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
      rw [entriesSnoc, sizeNext_agreed]
      have neutral (log : List (Entry Msg)) :
          rtoAfter tcpEndpointConfig.rto inc.agreed (log ++ sizeCongestionTail t current) =
            rtoAfter tcpEndpointConfig.rto inc.agreed log := by
        cases current with
        | none => simp [sizeCongestionTail]
        | some record =>
          exact TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ _ rfl
            (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [neutral, stepRto]
      exact TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ _ rfl
        (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    refine ⟨kept, ?_, fun y => ?_⟩
    · rw [entriesSnoc, sizeNext_agreed] at kept ⊢
      simp only [List.append_assoc] at kept ⊢
      exact TcpLayerRtoWhole.wholeRto_same kept (by
        cases current <;> simp [sizeCongestionTail, Entry.isRtt])
    · rw [entriesSnoc, sizeNext_agreed]
      have neutral (log : List (Entry Msg)) :
          lastSend tcpEndpointConfig.rto inc.agreed (log ++ sizeCongestionTail t current) y =
            lastSend tcpEndpointConfig.rto inc.agreed log y := by
        cases current with
        | none => simp [sizeCongestionTail]
        | some record =>
          exact TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ y trivial trivial
      rw [neutral, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ y trivial trivial]
      exact TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ y trivial trivial
  · have lastCallRead {V : Type} (selector : UserCall → Option V) :
        lastCall (entries (sizeNext inc t L current).log) selector =
          lastCall (entries inc.log) selector := by
      rw [entriesRead, lastCall_append]
      have noneRead : lastCall suffix selector = none := by cases current <;> rfl
      rw [noneRead]
      rfl
    have projected : proj (entries next.log) = next.proto := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold listening
      rw [lastCallRead, projected, endedRead, peerSynRead, nextSyns.1]
      rfl
    · unfold listens
      rw [lastCallRead]
    · rw [entriesRead, List.any_append]
      cases current <;> simp [suffix, sizeSuffix, sizeTagEntries, sizeCongestionTail, Entry.closeCall]
    · simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow,
        reportsOn, diffservNow, ttlNow, openedPassively, lastCallRead, and_self]
  · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf,
      TcpLayerLogReleased.releasedIn_eq_lastCall]
    rw [entriesRead, lastCall_append]
    have noneRead : lastCall suffix TcpLayerLogReleased.releaseCall = none := by
      cases current <;> rfl
    rw [noneRead]
    rfl
  · change awaitsAt (slotRecordId at_ row) (toHostLog (l ++ evs)) =
      awaitsAt (slotRecordId at_ row) (toHostLog l)
    rw [toHostLog_append]
    exact TcpLayerTopDataGeneralProcEvs.awaitsAt_append_quiet step.quiet
  · have ownSuffix : next.log = inc.log ++ suffix.map Ev.entry := sizeNext_log inc t L current
    change listenCarried inc.agreed next.log = listenCarried inc.agreed inc.log
    rw [ownSuffix]
    have quietListen : ∀ entry ∈ suffix,
        (∀ time call, entry ≠ Entry.user time call) ∧
        (∀ ev, entry.event? = some ev →
          (∀ send, ev ≠ .sent send) ∧ (∀ received, ev ≠ .received received)) := by
      intro entry member
      rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩
      · refine ⟨(fun _ _ impossible => by cases impossible), ?_⟩
        intro ev read
        change none = some ev at read
        cases read
      · refine ⟨(fun _ _ impossible => by cases impossible), ?_⟩
        intro ev read
        change some pathEvent = some ev at read
        obtain rfl := Option.some.inj read
        simp only [ne_eq, pathEvent, reduceCtorEq, not_false_eq_true, implies_true, and_self]
      · refine ⟨(fun _ _ impossible => by cases impossible), ?_⟩
        intro ev read
        change none = some ev at read
        cases read
    exact TcpLayerTopTimersTickRtoRmiLog.listenCarried_append
      inc.agreed suffix inc.log (started rfl) quietListen
  · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf]
    rw [protocolRead, agreementRead]
    have noSegment : ∀ entry ∈ suffix, TcpLayerTopLogKeepAlive.NoSegment entry :=
      fun entry member => ⟨(quietStall entry member).1.1, (quietStall entry member).1.2.1⟩
    refine ⟨?_, ?_, TcpLayerTopTimersUserTimeout.probesAnswered_snoc_nonTxRx _ _ _
      (fun _ impossible => by dsimp only [pathEvent] at impossible; cases impossible)
      (fun _ impossible => by dsimp only [pathEvent] at impossible; cases impossible)⟩
    · rw [entriesRead]
      exact TcpLayerTopLogKeepAlive.of_noSegment _
        (TcpLayerTopLogKeepAlive.keepAlivesUnanswered_snoc_noSegment _) _ _ noSegment
    · rw [entriesRead]
      exact TcpLayerTopLogKeepAlive.of_noSegment _
        (TcpLayerTopLogKeepAlive.lastKeepAliveTime_snoc_noSegment _) _ _ noSegment
  · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf]
    rw [entriesRead, agreementRead]
    have noIo (entry : Entry Msg) (member : entry ∈ suffix) :=
      (quietStall entry member).1
    refine ⟨TcpLayerTopTimersTickRtoRmiLog.sndState_append_nonTxRx _ _ _ noIo, ?_⟩
    intro y outstandingOld
    obtain ⟨_, stalled, _, _⟩ :=
      TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
        inc.agreed y t suffix (entries inc.log) quietStall outstandingOld
    exact ⟨stalled,
      TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet
        inc.agreed y suffix (entries inc.log) quietStall outstandingOld, fun k =>
      TcpLayerTopTimersTickRtoRmiLog.sameR1Stall_append_stallQuiet
        _ _ suffix _ k quietStall outstandingOld⟩
  · refine TcpLayerTopFrame.windowProbes_keptTo_of_silent suffix agreementRead entriesRead
      fun entry member => ?_
    have none := (quietStall entry member).1
    rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;> exact none
  · show ∀ y, newestOctet next.agreed next.proto y = true →
      newestOctet inc.agreed inc.proto y = true
    intro y newest
    rwa [protocolRead, agreementRead,
      TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at newest

/-- The observers the step keeps in `Phase.start`: all but what a return to
LISTEN carries, which grows with the log there. -/
def sizeObserversStart : List TcpLayerTopFrame.Obs :=
  [.ackSince, .names, .obl, .pathRoom, .bytesSent, .phase, .owed, .syns,
    .stateFlags, .rxProc, .pfx, .settingsRead, .rcv, .sentAcks, .ts, .snd, .ackAllowance,
    .live, .streams, .rto, .calls, .released, .awaits, .alive, .stall, .windowProbes, .newest]

theorem size_observers_start_kept {observer : TcpLayerTopFrame.Obs} {s s' : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {t L : Nat} {current : Option CongestionVars}
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc
      (sizeNext inc t L current))
    (nextPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (sizeNext inc t L current).log) inc.start.isReopened
      ((sizeNext inc t L current).own.any Ev.isRebuilt))
    (nextRoom : ∀ event ∈ (sizeNext inc t L current).proto, ∀ time limit,
      (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
        fixedHeaderLen + 12 ≤ limit)
    (member : observer ∈ sizeObserversStart) :
    observer.KeptTo deviceMtu (slotRecordId at_ row) l inc (l ++ evs) (sizeNext inc t L current) := by
  have inFull : observer ∈ sizeObservers := by
    simp only [sizeObserversStart, List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [sizeObservers, List.mem_cons, List.not_mem_nil, or_false]
    rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h <;> simp [h]
  refine size_observers_kept step (fun same => ?_) nextPending nextRoom inFull
  subst same
  simp [sizeObserversStart] at member

/-- A lower size refusal preserves the silent SYN deadline and its record. -/
theorem expiry_after_size {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {t L : Nat} {current : Option CongestionVars}
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc
      (sizeNext inc t L current))
    (nextPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (sizeNext inc t L current).log) inc.start.isReopened
      ((sizeNext inc t L current).own.any Ev.isRebuilt))
    (nextRoom : ∀ event ∈ (sizeNext inc t L current).proto, ∀ time limit,
      (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
        fixedHeaderLen + 12 ≤ limit)
    (state : row'.state = row.state) (timer : row'.timers.retransmit = row.timers.retransmit)
    (expiry : TcpLayerSynExpiry.Row row inc) : TcpLayerSynExpiry.Row row' (sizeNext inc t L current) := by
  have log := sizeNext_entries inc t L current
  obtain ⟨kept, _, _⟩ := size_observers_kept (observer := .rto) step
    (fun equal => nomatch equal) nextPending nextRoom (by decide)
  change rtoAfter tcpEndpointConfig.rto inc.agreed (entries (sizeNext inc t L current).log) =
    rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) at kept
  exact expiry.frame_entries state timer log rfl
    (TcpLayerSynExpiry.activeOpen_frame log (by cases current <;> rfl))
    (by cases current <;> simp [sizeSuffix, sizeTagEntries, sizeCongestionTail, TcpLayerSynExpiry.Arm])
    (by rw [← log, kept])

end TcpLayerSizeRefusal
