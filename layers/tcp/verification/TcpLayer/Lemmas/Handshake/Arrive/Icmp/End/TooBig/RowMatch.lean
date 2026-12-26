import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.TooBig.ReductionTail
import TcpLayer.Lemmas.Frame.DeviceMssSync
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.Reads.Append
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.OnTime.ExtendOwn
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Lists
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Cong
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Ecn
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Effect
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Records
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Note
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort.IcmpOpeningHardActiveResult
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Path.Native.CapAfterWrite
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Shared.IncReopensExtendLast
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Icmp.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Armed
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Retry
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.SmssLeSendMss

/-! # TcpLayerTopHandshakeArriveIcmpEnd: arrive_icmp_too_big_records -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj)

variable {M Bf Rn Rw Ow : Type}


/-- ICMP and its path and congestion notices leave the retransmission estimate alone. -/
theorem rtoAfter_path_reduction (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    (t limit : Nat) (err : IcmpError Msg) (current : Option CongestionVars) :
    rtoAfter p a (((tr ++ [.icmp t err]) ++ [.wire (.pathMtuReduced t limit)]) ++
      current.toList.map (Entry.congestion t)) = rtoAfter p a tr := by
  have path (log : List (Entry Msg)) :
      rtoAfter p a (log ++ [.wire (.pathMtuReduced t limit)]) = rtoAfter p a log := by
    have quiet : TcpProtoSpec.Progress.Quiet (.pathMtuReduced t limit) := ⟨rfl, rfl⟩
    have same : established a (proj (log ++ [.wire (.pathMtuReduced t limit)])) =
        established a (proj log) := by
      rw [TcpLayerTopDataRfc.proj_append]
      change established a (proj log ++ [.pathMtuReduced t limit]) = _
      unfold established
      rw [TcpProtoSpec.Progress.peerSyn_quiet quiet, TcpProtoSpec.Progress.sndState_quiet quiet]
    unfold rtoAfter
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [rtoStep]
    rw [same, Bool.and_assoc, Bool.and_not_self, Bool.and_false]
    rfl
  have tail (log : List (Entry Msg)) :
      rtoAfter p a (log ++ current.toList.map (Entry.congestion t)) = rtoAfter p a log := by
    cases current with
    | none => simp
    | some record =>
      exact TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ _ rfl nofun nofun nofun
  rw [tail, path, TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral p a tr (.icmp t err)
    rfl nofun nofun nofun]

theorem tooBig_cut_postMatch {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s sClock final : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs csNext : Nat → List (Inc Msg)}
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (at_ : Usize) (row reduced row1 : conn.Conn Bf Rn)
    (hslot : SlotSome mem s at_ row) (hft : HasFourTuple row.state)
    (mtu : U32) (qtl qihl : U16)
    (path : icmp.Conn.path_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mtu qtl qihl = ok reduced)
    (frame : IcmpPathRowFrame row reduced row1)
    (t : Nat) (incPath : Inc Msg)
    (init : List (Inc Msg))
    (reported : U32) (current : Option CongestionVars)
    (matchedPath : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [.clockTick t]) (slotRecordId at_ row) row incPath)
    (congestionRead : row1.congestion = reduced.congestion)
    (written : PathMtuWrite row reduced reported.val
      (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row))
    (nextRoom : ∀ event ∈ (tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current).proto,
      ∀ time limit,
        (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
          fixedHeaderLen + 12 ≤ limit)
    (nextPending : NoPendingEndpointObligations tcpEndpointConfig
      (tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current).agreed
      (entries (tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current).log)
      (tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current).start.isReopened
      ((tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current).own.any Ev.isRebuilt))
    (observedNow : congestionNow
      (entries (tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current).log) =
        current)
    (establishedTail : established incPath.agreed incPath.proto = true ↔ current.isSome = true)
    (nativeRecord : ∀ record, current = some record →
      record.cwnd = row1.congestion.cwnd.val ∧
      record.ssthresh = row1.congestion.ssthresh.val ∧
      record.smss = row1.congestion.mss.val)
    (pathMss sendMss congestionMss congestionWindow : U64) (owes : Bool)
    (stored : fictionet_layer_tcp.flight.Flight Rn)
    (rowShape : row1 = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with
        cwnd := congestionWindow, mss := congestionMss },
      flight := stored })
    (unchangedParts : ∀ part : TcpLayerTopFrame.Part,
      part ∉ [TcpLayerTopFrame.Part.agreed, .congestion] → part.Same row row1)
    (step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws sClock final cs csNext
      (l ++ [.clockTick t])
      (tooBigReductionTailBatch (slotRecordId at_ row) incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current)
      t at_ row row1 init incPath
      (tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current))
    (nextSyns :
      ourSyns (tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current).proto = ourSyns incPath.proto ∧
      peerSyns (tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current).proto = peerSyns incPath.proto ∧
      crossingSyns (tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current).proto = crossingSyns incPath.proto)
    (sent : row.send.iss.val < row.send.max.val)
    (started : phase incPath.agreed incPath.proto ≠ .start)
    (notSynRecv : established incPath.agreed incPath.proto = true → row.state ≠ .SynReceived) :
    let next := tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      ((l ++ [.clockTick t]) ++
        tooBigReductionTailBatch (slotRecordId at_ row) incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current)
      (slotRecordId at_ row) row1 next ∧
    entries next.log = entries incPath.log ++
      ([.icmp t (tcpErroredOf e),
        .wire (.pathMtuReduced t (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))] ++
        tooBigCongestionTail t current) ∧
    sndState next.agreed next.proto = sndState incPath.agreed incPath.proto ∧
    owedReplies next.agreed next.proto = owedReplies incPath.agreed incPath.proto := by
  let reductionLog (reported : U32) :=
    entries incPath.log ++ [.icmp t (tcpErroredOf e),
      .wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))]
  let incAfterReduction (reported : U32) : Inc Msg :=
    { incPath with own := incPath.own ++ [.entry (.icmp t (tcpErroredOf e)),
      .entry (.wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))))] }
  let congestionTail (current : Option CongestionVars) : List (Entry Msg) :=
    current.toList.map (Entry.congestion t)
  let incAfterReductionTail (reported : U32) (current : Option CongestionVars) : Inc Msg :=
    { incAfterReduction reported with
      own := (incAfterReduction reported).own ++ (congestionTail current).map Ev.entry }
  have reductionTailEntries := tooBig_reductionTail_entries incPath t e (TcpLayerTopRowPathNative.rowIpHeader row)
  have reductionTailProto := tooBig_reductionTail_proto incPath t e (TcpLayerTopRowPathNative.rowIpHeader row)
  let reductionTailTags (reported : U32) (current : Option CongestionVars) : List (Tagged Msg) :=
    [⟨some incPath.pair, none, .entry (.icmp t (tcpErroredOf e))⟩,
      ⟨none, none, .entry (.wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))))⟩] ++
      (congestionTail current).map (fun entry => ⟨none, none, .entry entry⟩)
  let reductionTailBatch (reported : U32) (current : Option CongestionVars) :
      List (CallsEv Msg) :=
    (reductionTailTags reported current).map
      (fun tag => .host (.conn (slotRecordId at_ row) tag))
  have nativeEffect := selected_too_big_native_effect _ _ _ _ path frame.afterShape frame.keepsOwed
  let next := incAfterReductionTail reported current
  let pathEvent : Event := .pathMtuReduced t
    (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
  have pathQuiet : TcpProtoSpec.Progress.Quiet pathEvent := ⟨rfl, rfl⟩
  have establishedRead : established next.agreed next.proto =
      established incPath.agreed incPath.proto := by
    change established incPath.agreed (incAfterReductionTail reported current).proto = _
    rw [reductionTailProto]
    unfold established
    rw [TcpProtoSpec.Progress.peerSyn_quiet pathQuiet,
      TcpProtoSpec.Progress.sndState_quiet pathQuiet]
  have settledRead : crossingOptionsSettled next.proto =
      crossingOptionsSettled incPath.proto := by
    unfold crossingOptionsSettled
    rw [nextSyns.1, nextSyns.2.1]
    have ackRead : crossingAckSeen next.proto = crossingAckSeen incPath.proto := by
      change crossingAckSeen (incAfterReductionTail reported current).proto = _
      rw [reductionTailProto]
      exact TcpProtoSpec.Progress.crossingAckSeen_quiet pathQuiet _
    rw [ackRead]
  have agreement : TcpLayerTopFrame.Fld.agreed_sync.holds deviceMtu
      (bufLaw laws) (runsLaw laws)
      ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
      (slotRecordId at_ row) row1 next := by
    intro four notSynSent
    have stateRead : row1.state = row.state := by rw [rowShape]
    rw [stateRead] at four notSynSent
    obtain ⟨oldMss, rcvShift, sndShift, stamps, paws, settled⟩ :=
      matchedPath.agreed_sync four notSynSent
    obtain ⟨_, _, _, _, _, _, nativeAgreement, _⟩ := nativeEffect
    obtain ⟨_, _, _, _, _, _, _, smaller, _, _, _, _, _, shape⟩ := written
    have sendBound : row1.agreed.send_mss.val ≤ row.agreed.send_mss.val := by
      rw [nativeAgreement, shape]
      exact smaller
    have exactMss : sendMss.val ≤ row.agreed.send_mss.val := by
      rw [rowShape] at sendBound
      exact sendBound
    rw [rowShape]
    refine ⟨Nat.le_trans exactMss oldMss, rcvShift, sndShift, stamps, paws, ?_⟩
    rw [establishedRead, nextSyns.2.2, settledRead]
    exact settled
  have peerSynRead : peerSyn next.proto = peerSyn incPath.proto := by
    change peerSyn (incAfterReductionTail reported current).proto = _
    rw [reductionTailProto]
    exact TcpProtoSpec.Progress.peerSyn_quiet pathQuiet _
  have receivesRead : rxs next.proto = rxs incPath.proto := by
    change rxs (incAfterReductionTail reported current).proto = _
    rw [reductionTailProto]
    exact TcpProtoSpec.Progress.rxs_quiet pathQuiet _
  have sendsRead : txs next.proto = txs incPath.proto := by
    change txs (incAfterReductionTail reported current).proto = _
    rw [reductionTailProto]
    exact TcpProtoSpec.Progress.txs_quiet pathQuiet _
  have phaseRead : phase next.agreed next.proto = phase incPath.agreed incPath.proto := by
    change phase incPath.agreed (proj (entries (incAfterReductionTail reported current).log)) = _
    rw [reductionTailEntries]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, same⟩ :=
      path_reduction_protocol_fields incPath.agreed (entries incPath.log)
        (congestionTail current) t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
        (tcpErroredOf e) (by cases current <;> rfl)
    exact same
  let suffix : List (Entry Msg) :=
    [.icmp t (tcpErroredOf e), .wire pathEvent] ++ congestionTail current
  have entriesRead : entries next.log = entries incPath.log ++ suffix := by
    change entries (incAfterReductionTail reported current).log = _
    rw [reductionTailEntries]
    simp only [tooBigReductionLog, tooBigCongestionTail, reductionLog, congestionTail,
      suffix, pathEvent, List.append_assoc, List.cons_append, List.nil_append]
  have suffixCases (entry : Entry Msg) (member : entry ∈ suffix) :
      entry = .icmp t (tcpErroredOf e) ∨ entry = .wire pathEvent ∨
        ∃ record, entry = .congestion t record := by
    simp only [suffix, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (rfl | rfl) | tail
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨record, _, rfl⟩ := List.mem_map.mp tail
      exact Or.inr (Or.inr ⟨record, rfl⟩)
  have sameSettings (entry : Entry Msg) (member : entry ∈ suffix) :
      entry.setting = false := by
    rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
  have quietStall (entry : Entry Msg) (member : entry ∈ suffix) :
      TcpLayerTopTimersTickRtoRmiLog.StallQuiet entry := by
    rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      intros <;> simp only [ne_eq, pathEvent, Entry.wire.injEq, reduceCtorEq, not_false_eq_true]
  have agreementRead : next.agreed = incPath.agreed := rfl
  have protocolRead : next.proto = incPath.proto ++ [pathEvent] :=
    reductionTailProto reported current
  have sndRead : sndState next.agreed next.proto = sndState incPath.agreed incPath.proto := by
    rw [protocolRead]
    exact TcpProtoSpec.Progress.sndState_quiet pathQuiet _ _
  have rcvRead : receiveState next.agreed next.proto =
      receiveState incPath.agreed incPath.proto := by
    rw [protocolRead]
    exact TcpProtoSpec.Progress.receiveState_quiet pathQuiet _ _
  have sentAcksRead : sentAcks next.agreed next.proto = sentAcks incPath.agreed incPath.proto := by
    rw [protocolRead]
    unfold sentAcks
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
    rfl
  have entriesSnoc : entries next.log =
      ((entries incPath.log ++ [.icmp t (tcpErroredOf e)]) ++ [.wire pathEvent]) ++
        congestionTail current := by
    rw [entriesRead]
    simp only [suffix, List.append_assoc, List.cons_append, List.nil_append]
  have endedRead : ended next.proto = ended incPath.proto := by
    rw [protocolRead, TcpProtoSpec.ResetProgress.ended_append]
    exact Bool.or_false _
  have repliesRead : owedReplies next.agreed next.proto =
      owedReplies incPath.agreed incPath.proto := by
    rw [protocolRead, agreementRead, TcpProtoSpec.ResetProgress.owedReplies_append]
    rfl
  have allowanceRead : ackAllowance next.agreed next.proto =
      ackAllowance incPath.agreed incPath.proto := by
    rw [protocolRead, agreementRead]
    unfold ackAllowance
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
    rfl
  let observers : List TcpLayerTopFrame.Obs :=
    [.ackSince, .names, .obl, .pathRoom, .bytesSent, .phase, .owed, .syns,
      .stateFlags, .rxProc, .pfx, .settingsRead, .rcv, .sentAcks, .ts, .snd, .ackAllowance,
      .live, .streams, .rto, .calls, .released, .awaits, .listenCarried, .alive, .stall, .probeLatch, .newest]
  have observerFrame (observer : TcpLayerTopFrame.Obs) (member : observer ∈ observers) :
      observer.KeptTo deviceMtu (slotRecordId at_ row) (l ++ [.clockTick t]) incPath
        ((l ++ [.clockTick t]) ++ reductionTailBatch reported current) next := by
    simp only [observers, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf, entriesRead]
      exact fun old => readSinceAck_append (fun entry member => by
        rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;> rfl) old
    · intro nameRead old
      exact (TcpLayerTopFrameHost.names_after step nameRead).mpr old
    · exact fun _ => nextPending
    · exact fun _ => nextRoom
    · intro clock
      change bytesSent (incAfterReductionTail reported current).proto clock =
        bytesSent incPath.proto clock
      rw [reductionTailProto]
      exact congrFun (TcpProtoSpec.Progress.bytesSent_quiet pathQuiet _) clock
    · exact phaseRead
    · exact repliesRead
    · refine ⟨nextSyns.1, nextSyns.2.1, peerSynRead, ?_,
        nextSyns.2.2, settledRead, establishedRead⟩
      unfold passiveOpen
      rw [peerSynRead]
    · change timeWait incPath.agreed (incAfterReductionTail reported current).proto = _ ∧
        closing incPath.agreed (incAfterReductionTail reported current).proto = _ ∧
        lastAck incPath.agreed (incAfterReductionTail reported current).proto = _ ∧
        ourFinAcked incPath.agreed (incAfterReductionTail reported current).proto = _
      rw [reductionTailProto]
      refine ⟨TcpProtoSpec.Progress.timeWait_quiet pathQuiet _ _, ?_,
        TcpProtoSpec.Progress.lastAck_quiet pathQuiet _ _,
        TcpProtoSpec.Progress.ourFinAcked_quiet pathQuiet _ _⟩
      unfold closing
      rw [TcpProtoSpec.Progress.activeClose_quiet pathQuiet,
        TcpProtoSpec.Progress.peerFinSeq_quiet pathQuiet,
        TcpProtoSpec.Progress.ourFinAcked_quiet pathQuiet]
    · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf, receivesRead, and_self]
    · exact ⟨suffix, entriesRead⟩
    · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf, entriesRead]
      exact settingsReads_append_noSettings _ _ _ _ _ _ sameSettings
    · have octets : recvOctets next.agreed next.proto =
          recvOctets incPath.agreed incPath.proto := by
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
    · refine ⟨rcvRead, fun n edge _ accepted => ?_⟩
      simpa only [TcpLayerTopFrame.SentAcksOk, sentAcksRead] using accepted
    · have stampRead : tsState next.agreed next.proto =
          tsState incPath.agreed incPath.proto := by
        rw [protocolRead]
        unfold tsState
        rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
        rfl
      simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf, stampRead]
      exact ⟨id, fun stamp read => ⟨stamp, read, rfl, rfl, rfl, rfl⟩⟩
    · refine ⟨sndRead, ?_, ?_, ?_, ?_⟩
      · rw [protocolRead]; exact TcpProtoSpec.Progress.ourFinSeq_quiet pathQuiet _
      · intro number
        rw [protocolRead]
        unfold sentBefore sentOctets
        rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
        rfl
      · rw [protocolRead, agreementRead]
        have unchanged : sndStep incPath.agreed (sndState incPath.agreed incPath.proto)
            (incPath.proto, pathEvent) = sndState incPath.agreed incPath.proto := rfl
        have noAdvance : lt32 (sndState incPath.agreed incPath.proto).una
            (sndState incPath.agreed incPath.proto).una = false := by
          rw [TcpLayerArrive.lt32_nat]; simp
        unfold ackedStreamOffset
        rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        change (if (sndState incPath.agreed incPath.proto).iss.isSome &&
            lt32 (sndState incPath.agreed incPath.proto).una
              (sndStep incPath.agreed (sndState incPath.agreed incPath.proto)
                (incPath.proto, pathEvent)).una then _ else _) = _
        simp only [unchanged, noAdvance, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · rw [protocolRead, agreementRead]
        exact TcpLayerEdge.maxOfferedEdge_not_received (fun _ h => nomatch h)
    · exact allowanceRead
    · have resetRead : awaitingRstClose next.proto = awaitingRstClose incPath.proto := by
        rw [protocolRead]
        unfold awaitingRstClose lastRxTx
        rw [List.filter_append]
        simp [pathEvent]
      have abortRead : (entries next.log).any Entry.abortCall =
          (entries incPath.log).any Entry.abortCall := by
        rw [entriesRead, List.any_append]
        cases current <;> simp [suffix, congestionTail, Entry.abortCall]
      have openRead : (entries next.log).any Entry.openCall =
          (entries incPath.log).any Entry.openCall := by
        rw [entriesRead, List.any_append]
        cases current <;> simp [suffix, congestionTail, Entry.openCall]
      have receivesLive : connectionLive next.agreed (entries next.log)
          next.start.isReopened = connectionLive incPath.agreed
            (entries incPath.log) incPath.start.isReopened := by
        change (((entries next.log).any Entry.openCall ||
            (next.start.isReopened && phase next.agreed next.proto != .start)) &&
            !ended next.proto) =
          (((entries incPath.log).any Entry.openCall ||
            (incPath.start.isReopened && phase incPath.agreed incPath.proto != .start)) &&
            !ended incPath.proto)
        rw [openRead, phaseRead, endedRead]
      refine ⟨fun active => endedRead.trans active, fun clear => resetRead.trans clear,
        fun _ => ?_, fun noAbort => abortRead.trans noAbort,
        fun active => receivesLive.trans active⟩
      rw [protocolRead]
      exact TcpProtoSpec.SendStream.pendingAbort_notSent _ pathEvent rfl
    · have stream : sendStream (entries next.log) = sendStream (entries incPath.log) := by
        rw [entriesRead]
        unfold sendStream
        rw [List.filterMap_append]
        cases current <;> simp [suffix, congestionTail]
      refine ⟨stream, congrArg List.length stream, ?_, ?_, ?_⟩
      · rw [entriesRead, agreementRead]
        simpa only [suffix, congestionTail, List.append_assoc] using
          (path_reduction_ecn_observers incPath.agreed (entries incPath.log) t
            (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
            (tcpErroredOf e) current).2.1
      · rw [entriesRead]
        unfold receivedStream
        rw [List.filterMap_append]
        cases current <;> simp [suffix, congestionTail]
      · rw [entriesSnoc]
        unfold urgentEndOffset
        cases current <;>
          simp only [congestionTail, Option.toList_none, Option.toList_some,
            List.map_cons, List.map_nil, List.append_nil]
        all_goals
          repeat rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc]
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    · have kept : rtoAfter tcpEndpointConfig.rto incPath.agreed (entries next.log) =
          rtoAfter tcpEndpointConfig.rto incPath.agreed (entries incPath.log) := by
        rw [entriesSnoc]
        exact rtoAfter_path_reduction _ _ _ _ _ _ _
      refine ⟨kept, ?_, fun y => ?_⟩
      · rw [entriesRead] at kept ⊢
        exact TcpLayerRtoWhole.wholeRto_same kept fun entry member => by
          rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
      · rw [entriesSnoc]
        have neutral (log : List (Entry Msg)) :
            lastSend tcpEndpointConfig.rto incPath.agreed (log ++ congestionTail current) y =
              lastSend tcpEndpointConfig.rto incPath.agreed log y := by
          cases current with
          | none => simp [congestionTail]
          | some record =>
            exact TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ y trivial trivial
        rw [neutral, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ y trivial trivial]
        exact TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt _ _ _ _ y trivial trivial
    · have lastCallRead {V : Type} (selector : UserCall → Option V) :
          lastCall (entries next.log) selector = lastCall (entries incPath.log) selector := by
        rw [entriesRead, lastCall_append]
        have noneRead : lastCall suffix selector = none := by cases current <;> rfl
        rw [noneRead]
        rfl
      have policy (defaults : Settings) :
          Settings.read defaults (entries next.log) = Settings.read defaults (entries incPath.log) := by
        rw [entriesRead, Settings.read_append, Settings.read_of_noSettings _ _ sameSettings]
      have projected : proj (entries next.log) = next.proto := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold listening
        rw [lastCallRead, projected, endedRead, peerSynRead, nextSyns.1]
        rfl
      · unfold listens
        rw [lastCallRead]
      · rw [entriesRead, List.any_append]
        cases current <;> simp [suffix, congestionTail, Entry.closeCall]
      · simp only [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow,
          reportsOn, diffservNow, ttlNow, openedPassively, lastCallRead, policy, and_self]
    · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf,
        TcpLayerLogReleased.releasedIn_eq_lastCall, entriesRead, lastCall_append]
      have noneRead : lastCall suffix TcpLayerLogReleased.releaseCall = none := by
        cases current <;> rfl
      rw [noneRead]
      rfl
    · change awaitsAt (slotRecordId at_ row)
          (toHostLog ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)) =
        awaitsAt (slotRecordId at_ row) (toHostLog (l ++ [.clockTick t]))
      rw [toHostLog_append]
      exact TcpLayerTopDataGeneralProcEvs.awaitsAt_append_quiet step.quiet
    · have ownSuffix : next.log = incPath.log ++ suffix.map Ev.entry := by
        change incPath.carried ++ ((incPath.own ++
          [.entry (.icmp t (tcpErroredOf e)), .entry (.wire pathEvent)]) ++
          (congestionTail current).map Ev.entry) =
            (incPath.carried ++ incPath.own) ++ suffix.map Ev.entry
        simp only [suffix, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append]
      change listenCarried incPath.agreed next.log =
        listenCarried incPath.agreed incPath.log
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
          simp only [ne_eq, pathEvent, reduceCtorEq, not_false_eq_true, implies_true,
            and_self]
        · refine ⟨(fun _ _ impossible => by cases impossible), ?_⟩
          intro ev read
          change none = some ev at read
          cases read
      exact TcpLayerTopTimersTickRtoRmiLog.listenCarried_append
        incPath.agreed suffix incPath.log started quietListen
    · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf,
        protocolRead, agreementRead]
      refine ⟨?_, ?_, TcpLayerTopTimersUserTimeout.probesAnswered_snoc_nonTxRx _ _ _
        (fun _ impossible => by dsimp only [pathEvent] at impossible; cases impossible)
        (fun _ impossible => by dsimp only [pathEvent] at impossible; cases impossible)⟩
      · unfold keepAlivesUnanswered
        rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
        rfl
      · unfold lastKeepAliveTime
        rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
        rfl
    · simp only [TcpLayerTopFrame.Obs.KeptTo, TcpLayerTopFrame.keptOf,
        entriesRead, agreementRead]
      have noIo (entry : Entry Msg) (member : entry ∈ suffix) :=
        (quietStall entry member).1
      refine ⟨TcpLayerTopTimersTickRtoRmiLog.sndState_append_nonTxRx
        _ _ _ noIo, ?_⟩
      intro y outstandingOld
      obtain ⟨_, stalled, _, _⟩ :=
        TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
          incPath.agreed y t suffix (entries incPath.log) quietStall
          outstandingOld
      exact ⟨stalled,
        TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet
          incPath.agreed y suffix (entries incPath.log) quietStall
          outstandingOld, fun k =>
        TcpLayerTopTimersTickRtoRmiLog.sameR1Stall_append_stallQuiet
          _ _ suffix _ k quietStall outstandingOld⟩
    · show probeLatched next.agreed next.proto = probeLatched incPath.agreed incPath.proto
      rw [protocolRead, probeLatched_snoc_of _ _ _ (fun _ h => by simp only [pathEvent] at h; cases h)
        (fun _ h => by simp only [pathEvent] at h; cases h) (fun _ _ h => by simp only [pathEvent] at h; cases h),
        agreementRead]
    · show ∀ y, newestOctet next.agreed next.proto y = true →
        newestOctet incPath.agreed incPath.proto y = true
      intro y newest
      rwa [protocolRead, agreementRead, TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at newest
  have karnKept : TcpLayerTopFrame.Fld.karn_sync.holds deviceMtu
      (bufLaw laws) (runsLaw laws)
      ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
      (slotRecordId at_ row) row1 next :=
    path_reduction_karn_sync (bufLaw laws) (runsLaw laws) matchedPath
      (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
      (by rw [rowShape]) (by rw [rowShape]) entriesRead agreementRead ⟨_, List.append_assoc _ _ _⟩
      (fun entry member => (quietStall entry member).1.1)
  have congestionKept : TcpLayerTopFrame.Fld.cong_sync.holds deviceMtu
      (bufLaw laws) (runsLaw laws)
      ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
      (slotRecordId at_ row) row1 next := by
    obtain ⟨_, _, _, _, _, _, agreed, _, segmentRead, _, window, _, segment⟩ :=
      nativeEffect
    obtain ⟨_, _, _, _, _, _, _, _, _, fitsReduced, _, _, _, reducedShape⟩ :=
      written
    have fits : row.agreed.send_mss.val ≤ row.congestion.mss.val →
        row1.agreed.send_mss.val ≤ row1.congestion.mss.val := by
      rw [agreed, segmentRead, reducedShape]
      exact fitsReduced
    change HasFourTuple row1.state → established next.agreed next.proto = true → _
    intro four establishedNow
    have establishedOld : established incPath.agreed incPath.proto = true :=
      establishedRead.symm.trans establishedNow
    have recordExists : ∃ record, current = some record := by
      cases selectedRecord : current with
      | none =>
        have impossible := establishedTail.mp establishedOld
        simp [selectedRecord] at impossible
      | some record => exact ⟨record, rfl⟩
    obtain ⟨record, selectedRecord⟩ := recordExists
    have recordLog : entries next.log = entries incPath.log ++
        [.icmp t (tcpErroredOf e), .wire pathEvent, .congestion t record] := by
      rw [entriesRead]
      change entries incPath.log ++
        ([.icmp t (tcpErroredOf e), .wire pathEvent] ++ congestionTail current) = _
      rw [selectedRecord]
      rfl
    have keeps : TcpLayerTopFrame.Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
        ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
        (slotRecordId at_ row) row1 next :=
      path_reduction_cong_sync (bufLaw laws) (runsLaw laws)
        matchedPath rowShape recordLog agreementRead
        (nativeRecord record selectedRecord) (window (notSynRecv establishedOld)) segment fits
    exact keeps four establishedNow
  have ecnKept : TcpLayerTopFrame.Fld.ecn_sync.holds deviceMtu
      (bufLaw laws) (runsLaw laws)
      ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
      (slotRecordId at_ row) row1 next := by
    have tailEntries :
        entries next.log = entries incPath.log ++
          [.icmp t (tcpErroredOf e), .wire pathEvent] ++
          current.toList.map (Entry.congestion t) := by
      simpa only [suffix, congestionTail, List.append_assoc] using entriesRead
    exact path_reduction_ecn_sync (bufLaw laws) (runsLaw laws)
      matchedPath tailEntries agreementRead (by rw [rowShape])
      (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
  have retransKept : TcpLayerTopFrame.Fld.retrans_sync.holds deviceMtu
      (bufLaw laws) (runsLaw laws)
      ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
      (slotRecordId at_ row) row1 next := by
    simp only [TcpLayerTopFrame.Fld.holds, rowShape, agreementRead, entriesRead]
    intro four inFlight
    change row.send.una.val < row.send.max.val at inFlight
    obtain ⟨issBound, _, flightBound⟩ :=
      TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslot four
    obtain ⟨iss, una, sentMax, _⟩ :=
      matchedPath.snd_sync four (Nat.lt_of_le_of_lt issBound inFlight)
    let y := UInt32.ofNat row.send.una.val
    have onFlight : outstanding (sndState incPath.agreed
        (proj (entries incPath.log))) y = true := by
      change outstanding (sndState incPath.agreed incPath.proto) y = true
      exact TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [iss]; rfl)
        una sentMax inFlight flightBound
    obtain ⟨_, stall, _, _⟩ :=
      TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
        incPath.agreed y t suffix (entries incPath.log) quietStall onFlight
    have probes := TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet
      incPath.agreed y suffix (entries incPath.log) quietStall onFlight
    obtain ⟨oldStall, since, probe, report⟩ := matchedPath.retrans_sync four inFlight
    refine ⟨stall.trans oldStall, since,
      fun zero => probes.trans (probe zero), ?_⟩
    intro advised enabled
    have reportsKept : reportsOn tcpEndpointConfig (entries incPath.log ++ suffix) =
        reportsOn tcpEndpointConfig (entries incPath.log) := by
      unfold reportsOn settingsNow
      rw [Settings.read_append, Settings.read_of_noSettings _ _ sameSettings]
    obtain ⟨k, time, same, reached, read⟩ := report advised (reportsKept ▸ enabled)
    have before : k < (entries incPath.log).length := same.elim (·.1) (·.1)
    exact ⟨k, time,
      TcpLayerTopTimersTickRtoRmiLog.sameR1Stall_append_stallQuiet _ _ _ _ _ quietStall onFlight
        same,
      by rw [List.take_append_of_le_length (Nat.le_of_lt before)]; exact reached,
      by rwa [List.getElem?_append_left before]⟩
  have cubicKept : TcpLayerTopFrame.Fld.cubic_sync.holds deviceMtu
      (bufLaw laws) (runsLaw laws)
      ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
      (slotRecordId at_ row) row1 next := by
    intro _ notTimeWait active
    have oldEpoch : row.cc.cubic.epoch_active = true := by
      rw [rowShape] at active
      exact active
    have old := matchedPath.cubic_sync hft
      (fun tw => notTimeWait (by rw [rowShape]; exact tw)) oldEpoch
    have issued := old.2.2.2.1
    have cwndKept : row1.congestion.cwnd = row.congestion.cwnd := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, window, reducedShape⟩ := written
      have reducedKept := window.kept (fun ⟨_, state⟩ => by
        rcases state with (syn | una) | acked
        · exact notSynRecv old.1 syn
        · rw [una] at issued
          exact (Nat.not_lt_of_ge (Nat.le_succ _)) issued
        · -- the window is rescaled only at SND.UNA = ISS + 1, before the epoch's data
          have una := congrArg UScalar.val acked
          rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far] at una
          have bound := Nat.min_le_left (row.send.iss.val + (1#u64).val) seq.FAR.val
          have one : (1#u64 : U64).val = 1 := rfl
          rw [one] at una bound
          exact (Nat.not_lt_of_ge (una.le.trans bound)) issued)
      rw [congestionRead, reducedKept]
    obtain ⟨⟨previous, prevRecord, prevCwnd, _, _⟩, _⟩ :=
      matchedPath.cong_sync hft old.1
    obtain ⟨record, selectedRecord⟩ : ∃ record, current = some record := by
      cases chosen : current
      · have present := establishedTail.mp old.1
        rw [chosen] at present
        cases present
      · exact ⟨_, rfl⟩
    have recordCwnd : record.cwnd = previous.cwnd := by
      exact ((nativeRecord record selectedRecord).1.trans
        (congrArg UScalar.val cwndKept)).trans prevCwnd.symm
    let icmpEntry : Entry Msg := .icmp t (tcpErroredOf e)
    let pathEntry : Entry Msg := .wire pathEvent
    let priorEntries := (entries incPath.log ++ [icmpEntry]) ++ [pathEntry]
    have appended : entries next.log = priorEntries ++ [.congestion t record] := by
      rw [entriesRead]
      change entries incPath.log ++ ([icmpEntry, pathEntry] ++ congestionTail current) = _
      rw [selectedRecord]
      simp [priorEntries, congestionTail, List.append_assoc]
    have bounds : cubicCaBounds next.agreed (entries next.log) =
        cubicCaBounds incPath.agreed (entries incPath.log) := by
      rw [agreementRead, appended]
      exact cubic_bounds_after_path_report incPath.agreed (entries incPath.log)
        t t (tcpErroredOf e) pathEvent previous record prevRecord recordCwnd
    rw [establishedRead, bounds, rowShape]
    have oldWindow : congestionWindow = row.congestion.cwnd := by
      rw [rowShape] at cwndKept
      exact cwndKept
    simp only [oldWindow]
    exact old
  let provedFields : List TcpLayerTopFrame.Fld :=
    [.agreed_sync, .listen_sync, .syn_sent_syns, .agreed_scaling_sync,
      .agreed_sack_sync, .repair_sack_sync,
      .receive_mss_ok, .device_mss_sync, .smss_le_send_mss, .ecn_setup_syn_ack, .crossing_offers, .ts_sync,
      .ack_allowance_sync, .karn_sync, .cong_sync, .cubic_sync, .ecn_sync, .retrans_sync,
      .syn_unacked_syn_acks, .syn_ack_ts_stamps, .syn_ack_ts_offer, .unacked_rx_le, .stream_closed,
      .invalid_ack_sync]
  have proveField (field : TcpLayerTopFrame.Fld) (member : field ∈ provedFields) :
      field.holds deviceMtu (bufLaw laws) (runsLaw laws)
        ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
        (slotRecordId at_ row) row1 next := by
    simp only [provedFields, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact agreement
    · intro state
      have four := hft
      rw [rowShape] at state
      rw [state] at four
      exact four.elim
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, nextSyns.1]
      exact matchedPath.syn_sent_syns
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, nextSyns.2.1]
      exact matchedPath.agreed_scaling_sync
    · simp only [TcpLayerTopFrame.Fld.holds]
      have nextPeer : peerSyn next.proto = peerSyn incPath.proto := by
        change peerSyn (incAfterReductionTail reported current).proto = _
        rw [reductionTailProto]
        exact TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)
      rw [rowShape, nextPeer, nextSyns.1]
      exact matchedPath.agreed_sack_sync
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape]
      exact matchedPath.repair_sack_sync
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape]
      exact matchedPath.receive_mss_ok
    · have sendBound : row1.agreed.send_mss.val ≤ row.agreed.send_mss.val := by
        obtain ⟨_, _, _, _, _, _, nativeAgreement, _⟩ := nativeEffect
        obtain ⟨_, _, _, _, _, _, _, smaller, _, _, _, _, _, shape⟩ := written
        rw [nativeAgreement, shape]; exact smaller
      exact TcpLayerTopFrame.device_mss_sync_frame matchedPath.device_mss_sync
        (by rw [rowShape]; exact id) sendBound (by rw [rowShape]) (by rw [rowShape])
    · -- the write lowers the SMSS with the send MSS (`PathMtuWrite.smss_le_send_mss`)
      have reducedLe := TcpLayerTopHandshakeIcmpSpecs.PathMtuWrite.smss_le_send_mss written
        (matchedPath.smss_le_send_mss hft)
      obtain ⟨_, _, _, _, _, _, nativeAgreement, _⟩ := nativeEffect
      intro _
      show row1.congestion.mss.val ≤ row1.agreed.send_mss.val
      rw [congestionRead, nativeAgreement]
      exact reducedLe
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, nextSyns.2.1]
      exact matchedPath.ecn_setup_syn_ack
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, establishedRead, nextSyns.2.2, settledRead, nextSyns.1, nextSyns.2.1]
      exact matchedPath.crossing_offers
    · have stampRead : tsState next.agreed next.proto =
          tsState incPath.agreed incPath.proto := by
        rw [protocolRead, agreementRead]
        unfold tsState
        rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
        rfl
      have bytesRead : bytesSent next.proto = bytesSent incPath.proto := by
        rw [protocolRead]
        exact TcpProtoSpec.Progress.bytesSent_quiet pathQuiet _
      simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, stampRead, bytesRead]
      exact matchedPath.ts_sync
    · simp only [TcpLayerTopFrame.Fld.holds]
      have exactMss : sendMss.val ≤ row.agreed.send_mss.val := by
        obtain ⟨_, _, _, _, _, _, nativeAgreement, _⟩ := nativeEffect
        obtain ⟨_, _, _, _, _, _, _, smaller, _, _, _, _, _, shape⟩ := written
        have sendBound : row1.agreed.send_mss.val ≤ row.agreed.send_mss.val := by
          rw [nativeAgreement, shape]; exact smaller
        rw [rowShape] at sendBound
        exact sendBound
      rw [rowShape, allowanceRead, repliesRead]
      intro four hns
      obtain ⟨a1, a2, a3⟩ := matchedPath.ack_allowance_sync four hns
      refine ⟨a1, a2, fun ho => ?_⟩
      rcases a3 ho with h | h | hopen
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ?_)
        unfold OfferOpens at hopen ⊢
        exact wndOf_scaled_step_mono (min_le_min (le_refl _) exactMss) hopen
    · exact karnKept
    · exact congestionKept
    · exact cubicKept
    · exact ecnKept
    · exact retransKept
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, nextSyns.1, nextSyns.2.2]
      exact matchedPath.syn_unacked_syn_acks
    · simp only [TcpLayerTopFrame.Fld.holds]
      rw [rowShape, nextSyns.1]
      exact matchedPath.syn_ack_ts_stamps
    · exact TcpLayerTopInv.syn_ack_ts_offer_of_append matchedPath (by rw [rowShape])
        (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape]) nextSyns.1
        (TcpLayerTopInv.peerInitialSyn_of_peerSyns_eq nextSyns.2.1) ⟨_, entriesRead⟩
    · simp only [TcpLayerTopFrame.Fld.holds]
      exact TcpLayerTopInv.unackedRxLe_quiet matchedPath.unacked_rx_le
        (fun h => by rw [rowShape] at h; exact h) (fun h => by rw [rowShape] at h; exact h)
        (fun _ => ⟨agreementRead, Nat.le_of_eq (by rw [rowShape]), Nat.le_of_eq (by rw [rowShape])⟩)
        [pathEvent] protocolRead (fun r hr => by simp [pathEvent] at hr)
    · -- `stream_closed`: the ICMP report is quiet; the reduction closes its own `pmtu`
      -- trigger with the congestion record after it, logged whenever a congestion state is
      -- in force (`establishedTail`); with none in force it is no trigger.
      show StreamClosed deviceMtu (network next.pair) next.agreed (entries next.log)
      have noRx : ∀ entry ∈ suffix, ∀ r, entry.event? = some (.received r) →
          r.d.action ≠ .process := by
        intro entry member r hr
        rcases suffixCases entry member with rfl | rfl | ⟨_, rfl⟩ <;>
          simp [Entry.event?, pathEvent] at hr
      rw [entriesRead]
      refine matchedPath.stream_closed.append_ok ?_
        (TcpLayerTopStreamClosed.twLive_append _ _ _ noRx)
      intro j entry hj
      rw [TcpLayerTopStreamClosed.take_len_add]
      cases hcur : current with
      | none =>
        simp only [suffix, congestionTail, hcur, Option.toList_none, List.map_nil,
          List.append_nil] at hj
        rcases j with _ | _ | j <;> simp at hj
        · subst hj; right; left; trivial
        · subst hj; left
          refine ⟨?_, fun _ h => by cases h⟩
          have hnow := observedNow
          rw [entriesSnoc, hcur] at hnow
          simp only [congestionTail, Option.toList_none, List.map_nil, List.append_nil] at hnow
          rw [TcpLayerTopStreamClosed.congestionNow_snoc_quiet' _ _ (by intro _ _ h; cases h)
            (by intro _ _ h; cases h)] at hnow
          simpa [suffix] using hnow
      | some record =>
        simp only [suffix, congestionTail, hcur, Option.toList_some, List.map_cons,
          List.map_nil] at hj
        rcases j with _ | _ | _ | j <;> simp at hj
        · subst hj; right; left; trivial
        · subst hj; right; right; right; right; left
          refine ⟨t, _, rfl, fun _ _ _ _ _ _ _ => ⟨2, t, record, by omega, ?_⟩⟩
          simp [suffix, congestionTail, hcur]
        · -- the record keeps cwnd in segments: the initial-window rescale (icmp.rs) scales it
          -- with the SMSS, and otherwise an established row keeps cwnd (`PathMtuWindow`)
          subst hj; right; right; left
          refine ⟨t, record, rfl, fun pc hpc hcut _ _ => ?_⟩
          exfalso
          have establishedOld : established incPath.agreed incPath.proto = true :=
            establishedTail.mpr (by rw [hcur]; rfl)
          obtain ⟨⟨previous, seen, oldWindow, _, oldMss⟩, _⟩ :=
            matchedPath.cong_sync hft establishedOld
          rw [TcpLayerTopStreamClosed.take_len_add,
            show (0 + 1 + 1 : Nat) = 2 from rfl] at hpc
          have h2 : suffix.take 2 = [.icmp t (tcpErroredOf e), .wire pathEvent] := by
            simp [suffix]
          rw [h2, show entries incPath.log ++ [Entry.icmp t (tcpErroredOf e), .wire pathEvent] =
              (entries incPath.log ++ [.icmp t (tcpErroredOf e)]) ++ [.wire pathEvent] by simp,
            TcpLayerTopStreamClosed.congestionNow_snoc_quiet' _ _ (by intro _ _ h; cases h)
              (by intro _ _ h; cases h),
            TcpLayerTopStreamClosed.congestionNow_snoc_quiet' _ _ (by intro _ _ h; cases h)
              (by intro _ _ h; cases h), seen] at hpc
          obtain rfl := Option.some.inj hpc
          obtain ⟨rc, _, rm⟩ := nativeRecord record hcur
          have hseg := hcut.2
          rw [rc, rm, oldWindow, oldMss] at hseg
          obtain ⟨_, _, cmss, _, _, _, _, _, hcle, _, _, _, hwin, hshape⟩ := written
          have hredMss : reduced.congestion.mss = cmss := by rw [hshape]
          have hunaIss : row.send.iss.val < row.send.una.val := by
            have acked := (matchedPath.snd_sync hft sent).2.2.2.1
            have h := establishedOld
            unfold established at h
            rw [acked] at h
            simp at h
            exact h.2
          have sent : ¬ PathPreData row := by
            rintro (h | h)
            · exact notSynRecv establishedOld h
            · have := congrArg UScalar.val h; omega
          -- the window is kept or rescaled with the SMSS, never cut below the rescale
          have scaled := hwin.scaled_le_of_sent hcle sent
          rw [congestionRead, hredMss] at hseg
          omega
    · simp only [TcpLayerTopFrame.Fld.holds]
      intro four rb k
      rw [rowShape] at four
      rw [rowShape, agreementRead, protocolRead,
        TcpProtoSpec.invalidAckAt_snoc_nonReceived _ _ _ _ (by intro _ h; dsimp only [pathEvent] at h; cases h)]
      exact matchedPath.invalid_ack_sync four rb k
  have postMatch : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)
      (slotRecordId at_ row) row1 next := by
    refine TcpLayerTopFrame.rowMatchesInc_step matchedPath
      [.agreed, .congestion] unchangedParts ⟨rfl, rfl⟩
      observers observerFrame [] (by simp) false (by simp) ?_
    intro field required
    have covered (state : conn.State) : TcpLayerTopFrame.Fld.all.all
        (fun field => !(field.Needs [.agreed, .congestion] observers [] false state state) ||
          decide (field ∈ provedFields)) = true := by
      cases state <;> decide
    rw [rowShape] at required
    have member := List.all_eq_true.mp (covered row.state) field
      (TcpLayerTopFrame.Fld.mem_all field)
    rw [required] at member
    exact proveField field (by simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      using member)
  exact ⟨postMatch, entriesRead, sndRead, repliesRead⟩

end TcpLayerTopHandshakeArriveIcmpEnd
