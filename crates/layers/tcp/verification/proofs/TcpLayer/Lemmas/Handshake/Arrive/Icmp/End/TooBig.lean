import RfcFormTcpCalls.PathAndReceive
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHost
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.TooBig.ReductionTail
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.TooBig.RowMatch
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
import TcpLayer.Lemmas.Late.AnsweredKept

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

/-- The ICMP Packet Too Big branch of `arrive_icmp_records` for an MTU at or above the
floor: the clock step selects the row's path, and the native path-MTU cut (or its
absence) gives the records step. Split out of `arrive_icmp_records`, which sits at its
heartbeat limit; its hypotheses are the facts that proof has at this branch. -/
theorem arrive_icmp_too_big_records {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreadsW : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnbW : NotBeforeInv deviceMtu mem laws s cs l) (hdueW : DueInv deviceMtu mem laws s cs l)
    (hrec : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs)
    (heff : eff.val = max s.clock.val (callTime now))
    (harr_of : ∀ s', Tcp.report mem ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) e = ok s' →
      (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done, s'))
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (at_ : Usize) (row reduced row1 : conn.Conn Bf Rn)
    (row_mut_back : Option (conn.Conn Bf Rn) → Rw)
    (hslot : SlotSome mem s at_ row) (hft : HasFourTuple row.state)
    (hqpair_row : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (qseq : U32) (hqseq_spec : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat qseq.val))
    (msg : fictionet_interface_datagrams.IcmpMessage)
    (hmsg : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (hback_of : ∀ r_new : conn.Conn Bf Rn,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (row_mut_back (some r_new)) =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (row_mut_back (some r_new)) j =
        if j = at_ then ok (some r_new) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (mtu : U32) (qtl qihl : U16) (pos : U64)
    (hlift : seq.lift_seq row.send.una qseq = ok pos)
    (huna_le : row.send.una ≤ pos) (hpos_lt : pos < row.send.max)
    (hreading : icmp.reading msg (tcpErroredOf e).ipv6 = ok (.TooBig mtu))
    (path : icmp.Conn.path_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mtu qtl qihl = ok reduced)
    (frame : IcmpPathRowFrame row reduced row1)
    (retry : (¬ (reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
        reduced.incarnation.send.iss < reduced.incarnation.send.una) ∧ row1 = reduced) ∨
      ((reduced.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss ∧
          reduced.incarnation.send.iss < reduced.incarnation.send.una) ∧
        flight.Flight.begin_retry mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst reduced.flight reduced.incarnation.send.una
          reduced.incarnation.send.max reduced.incarnation.agreed.send_mss
          (TcpEffect.icmpRetryFin reduced) = ok row1.flight))
    (flightAfter : FlightWf (runsLaw laws) row1.flight row1.send.iss.val row1.send.una.val
      row1.send.max.val (max row.send.una.val (row.send.iss.val + 1) + row.send_buffer.len.val))
    (legacyQuote : (tcpErroredOf e).ipv6 = false →
      qtl.val = (tcpErroredOf e).quotedTotalLength ∧
      qihl.val = (tcpErroredOf e).quotedHeaderLength ∧ (tcpErroredOf e).quotedHeaderLength ≤ 60)
    (selectedIPv4 : (tcpErroredOf e).ipv6 = false → quotedNetworkIpv6 row.ends.network = false)
    (tb : Option fictionet_interface_datagrams.TooBig)
    (hreport : Tcp.report mem ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) e = ok
      (if row.reports.pending then
        { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with
          rows := row_mut_back (some row1), reports_owed := true, too_big := tb }
      else { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with
        rows := row_mut_back (some row1), too_big := tb }))
    (selectedFamily : quotedNetworkIpv6 row.ends.network = (tcpErroredOf e).ipv6)
    (controlBounds : 2 ≤ (tcpErroredOf e).messageLength)
    (below : ¬ (if (tcpErroredOf e).ipv6 then mtu < icmp.MTU_MIN_V6 else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4)) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Error p e)) := by
  let v6 : Bool := (tcpErroredOf e).ipv6
  have hreading : icmp.reading msg v6 = ok (.TooBig mtu) := hreading
  have legacyQuote (ipv4 : v6 = false) :
      qtl.val = (tcpErroredOf e).quotedTotalLength ∧
      qihl.val = (tcpErroredOf e).quotedHeaderLength ∧ (tcpErroredOf e).quotedHeaderLength ≤ 60 :=
    legacyQuote ipv4
  have selectedIPv4 (ipv4 : v6 = false) : quotedNetworkIpv6 row.ends.network = false := selectedIPv4 ipv4
  have selectedFamily : quotedNetworkIpv6 row.ends.network = v6 := selectedFamily
  have below : ¬ (if v6 then mtu < icmp.MTU_MIN_V6 else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4) := below
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hf_i := (hrows.slot_wf at_ row hslot).connected hft
  have nativeEffect := selected_too_big_native_effect _ _ _ _ path frame.afterShape frame.keepsOwed
  have owesAfter := nativeEffect.2.2.2.2.2.2.2.2.2.1
  have keepsOwes (old : row.owes = true) : row1.owes = true := owesAfter (.inl old)
  let final : Tcp M Bf Rn Rw Ow :=
    if row.reports.pending then
      { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with
        rows := row_mut_back (some row1), reports_owed := true, too_big := tb }
    else { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with
      rows := row_mut_back (some row1), too_big := tb }
  have reportRun : Tcp.report mem ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) e = ok final := hreport
  have congestionRead : row1.congestion = reduced.congestion := by rw [frame.afterShape]
  have cappedPath (inc : Inc Msg) (matched : TcpLayerTopRowPath.RowPathCong deviceMtu reduced inc) :
      TcpLayerTopRowPath.RowPathCong deviceMtu row1 inc := by
    rw [frame.afterShape]
    exact matched.of_same (fun f t => ⟨f, t⟩) rfl rfl rfl rfl (fun _ => rfl)

  obtain ⟨incPath, clockedRel, pathReads, pathRows, pathNotBefore, pathDue,
      activePath, pathCong, livePath, atTime, onTime⟩ :=
    TcpLayerTopRowsInvPlusSteps.clock_step_selected_path now hRel hreadsW ⟨hrows, hrec⟩
      hnbW hdueW hslot hft ⟨huna_le, hpos_lt⟩
  obtain ⟨selectedPath, _, lastPath, matchedPath⟩ := activePath
  have recorded := List.mem_of_getLast? lastPath
  have record := pathReads.1 (slotRecordId at_ row) matchedPath.in_names
  obtain ⟨net, networkRead, eventOk, trace⟩ := record.2.2.2.2.2.2.2.2 incPath recorded
  have sent : row.send.iss.val < row.send.max.val :=
    Nat.lt_of_le_of_lt hf_i.iss_le_una (Nat.lt_of_le_of_lt huna_le hpos_lt)
  obtain ⟨issRead, unaRead, nextRead, _, _⟩ := matchedPath.snd_sync hft sent
  have cycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have flight : (tcpErroredOf e).seqInFlight incPath.agreed incPath.proto = true :=
    seqInFlight_of_lift_seq (by rw [issRead]; rfl) unaRead nextRead hqseq_spec
      (by have := hf_i.iss_min; have := hf_i.iss_le_una; omega)
      (by have := hf_i.una_le_next; have := hf_i.next_le_max; have := hf_i.max_lt_limit; omega)
      (span_of_room hf_i.send_room) hlift huna_le hpos_lt
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let pathOffer := hostStaleOffer (toHostLog (l ++ [.clockTick t])) cs (slotRecordId at_ row) incPath
  let pathHanded := hostHandedOff (toHostLog (l ++ [.clockTick t])) cs (slotRecordId at_ row) incPath
  have timeRead : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]
    exact Nat.max_comm _ _
  have steppedClock : (TcpLayerStepClock.stepped s now).clock.val = eff.val := by
    rw [TcpLayerStepClock.stepped_clock, TcpLayerStepClock.effNow_val, heff]
    exact Nat.max_comm _ _
  have started : phase incPath.agreed incPath.proto ≠ .start := by
    rw [matchedPath.phase_eq]
    cases state : row.state <;>
      simp [rowPhase, state, HasFourTuple, sent] at hft ⊢
  have logTime : ∀ event ∈ toHostLog (l ++ [.clockTick t]), ∀ time,
      event.time = some time → time ≤ t := by
    intro event member time read
    rw [timeRead, ← steppedClock]
    exact clockedRel.clock_inv.host_time_le event member time read
  have traceTime : ∀ entry ∈ entries incPath.log, entry.time ≤ t :=
    inc_entries_time_le pathReads matchedPath.in_names recorded logTime
  have nativePath := TcpLayerTopRowPathNative.path_mtu_row_path
    mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
    mtu qtl qihl path pathCong hft
  have networkFamily : net.version = if v6 then .v6 else .v4 := by
    have rowVersion : net.version = TcpLayerTopRowPath.rowIpVersion row := by
      rw [← matchedPath.pair_eq hft] at networkRead
      unfold endsToPair at networkRead
      cases family : row.ends.network <;>
        simp only [family, network, Option.some.injEq] at networkRead <;>
        subst net <;> simp [TcpLayerTopRowPath.rowIpVersion, family, Network.version]
    rw [rowVersion, ← selectedFamily]
    cases family : row.ends.network <;>
      simp [TcpLayerTopRowPath.rowIpVersion, quotedNetworkIpv6, family]
  have noPending := matchedPath.no_pending_obl
  have lastAckLive : lastAck incPath.agreed incPath.proto = true →
      ourFinAcked incPath.agreed incPath.proto = false := by
    intro last
    have lastRead := (matchedPath.state_sync hft).2.2.1
    have ackRead := (matchedPath.state_sync hft).2.2.2
    rw [last] at lastRead
    cases state : row.state <;> simp only [state] at lastRead ackRead
    all_goals first | exact ackRead | cases lastRead
  have noTimeWait : timeWait incPath.agreed incPath.proto = false := by
    rw [(matchedPath.state_sync hft).1]
    cases state : row.state <;> first | rfl | exact (livePath state).elim
  have timeWaitLive (waiting : timeWait incPath.agreed incPath.proto = true) :
      t < twAnchor incPath.agreed incPath.proto + 2 * mslMs := by
    rw [noTimeWait] at waiting
    cases waiting
  let pathCap := TcpLayerTopRowPath.cfgPath deviceMtu config.receive_bytes key
    (TcpLayerTopRowPath.rowIpVersion row) [] - fixedHeaderLen
  have explicitTrace
      (nonzero : mtu ≠ 0#u32)
      (cut : min reduced.send_cold.path_mss.val pathCap <
        min row.send_cold.path_mss.val pathCap) :=
    TcpLayerTopRowPathNative.explicit_reduction_trace_of_path_cut
      config.receive_bytes key matchedPath pathCong hft networkRead
      t e msg v6 mtu qtl qihl nonzero path cut trace noPending traceTime
      hmsg controlBounds hreading rfl networkFamily hproto6 flight
      matchedPath.not_ended matchedPath.not_awaiting_rst matchedPath.not_pending_abort
      lastAckLive timeWaitLive
  have legacyTrace
      (ipv4 : v6 = false) (zero : mtu = 0#u32)
      (cut : min reduced.send_cold.path_mss.val pathCap <
        min row.send_cold.path_mss.val pathCap) :=
    TcpLayerTopRowPathNative.legacy_reduction_trace_of_path_update
      config.receive_bytes key matchedPath pathCong hft livePath networkRead
      (selectedIPv4 ipv4) t e msg qtl qihl (by simpa only [zero] using path)
      (Or.inr cut) trace noPending traceTime hmsg controlBounds
      (by simpa only [ipv4, zero] using hreading) ipv4 hproto6 flight
      (legacyQuote ipv4).1 matchedPath.not_ended matchedPath.not_awaiting_rst
      matchedPath.not_pending_abort lastAckLive timeWaitLive
  have notSynRecv (establishedRow : established incPath.agreed incPath.proto = true) :
      row.state ≠ .SynReceived := by
    intro synRecv
    have unacked := (pathRows.1.syn_una_iss_sync at_ row selectedPath hft).1
      (Or.inr synRecv)
    have acked := (matchedPath.snd_sync hft sent).2.2.2.1
    unfold established at establishedRow
    rw [acked, unacked] at establishedRow
    simp at establishedRow
  let reductionLog (reported : U32) :=
    entries incPath.log ++ [.icmp t (tcpErroredOf e),
      .wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))]
  let incAfterReduction (reported : U32) : Inc Msg :=
    { incPath with own := incPath.own ++ [.entry (.icmp t (tcpErroredOf e)),
      .entry (.wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))))] }
  have incAfterReductionEntries := tooBig_incAfterReduction_entries incPath t e (TcpLayerTopRowPathNative.rowIpHeader row)
  let congestionTail (current : Option CongestionVars) : List (Entry Msg) :=
    current.toList.map (Entry.congestion t)
  let incAfterReductionTail (reported : U32) (current : Option CongestionVars) : Inc Msg :=
    { incAfterReduction reported with
      own := (incAfterReduction reported).own ++ (congestionTail current).map Ev.entry }
  have reductionTailEntries := tooBig_reductionTail_entries incPath t e (TcpLayerTopRowPathNative.rowIpHeader row)
  let reductionTailTags (reported : U32) (current : Option CongestionVars) : List (Tagged Msg) :=
    [⟨some incPath.pair, none, .entry (.icmp t (tcpErroredOf e))⟩,
      ⟨none, none, .entry (.wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))))⟩] ++
      (congestionTail current).map (fun entry => ⟨none, none, .entry entry⟩)
  have reductionTailProto := tooBig_reductionTail_proto incPath t e (TcpLayerTopRowPathNative.rowIpHeader row)
  let reductionTailBatch (reported : U32) (current : Option CongestionVars) :
      List (CallsEv Msg) :=
    (reductionTailTags reported current).map
      (fun tag => .host (.conn (slotRecordId at_ row) tag))
  let reductionTailCalls (reported : U32) (current : Option CongestionVars) :
      List (CallsEv Msg) :=
    .clockTick t :: reductionTailBatch reported current
  have reductionTailCallsLog := tooBig_reductionTail_calls_log l (slotRecordId at_ row) incPath t e (TcpLayerTopRowPathNative.rowIpHeader row)
  have pathRowAfterReduction := tooBig_pathRowAfterReduction row reduced row1 incPath t e mtu qtl qihl hft path pathCong cappedPath
  have reducedRecordTail :=
    tooBig_reduced_record_tail now e cs hproto6 at_ row reduced row1 hft hqpair_row
      mtu qtl qihl path frame selectedFamily below incPath clockedRel pathReads pathRows
      selectedPath lastPath matchedPath pathCong livePath net networkRead eventOk trace
      started logTime traceTime notSynRecv explicitTrace legacyTrace
  by_cases cut : min reduced.send_cold.path_mss.val pathCap <
      min row.send_cold.path_mss.val pathCap
  · obtain ⟨reported, current, init, selected, written, nextReads, atCalls, nextOk,
        nextPath, nextRoom, nextPending, observedNow, establishedTail, nativeRecord⟩ :=
      reducedRecordTail cut
    let sClock := TcpLayerStepClock.stepped s now
    let next := incAfterReductionTail reported current
    let csNext := Function.update cs (slotRecordId at_ row) (init ++ [next])
    have clockRows : sClock.rows = s.rows := by
      simp only [sClock, TcpLayerStepClock.stepped_eq]
    have finalRows : final.rows = row_mut_back (some row1) := by
      unfold final
      split <;> rfl
    have finalRowShape :
        ∃ (pathMss sendMss congestionMss congestionWindow : U64) (owes : Bool)
          (stored : fictionet_layer_tcp.flight.Flight Rn),
          (row.agreed.send_mss = row.congestion.mss → sendMss = congestionMss) ∧
          (row.state = .SynReceived ∨ row.send.una = row.send.iss →
            PathMtuWindow row congestionMss congestionWindow) ∧
          congestionMss.val ≤ row.congestion.mss.val ∧
          congestionWindow.val ≤ row.congestion.cwnd.val ∧
          (row.congestion.mss.val ≤ row.congestion.cwnd.val →
            congestionMss.val ≤ congestionWindow.val) ∧
          (row.send.una.val = row.send.iss.val + 1 →
            row.congestion.cwnd.val ≤ row.congestion.mss.val →
            congestionWindow.val ≤ congestionMss.val) ∧
          FlightSlotWf (runsLaw laws) stored row.send.iss row.send.una row.send.max
            row.send_buffer.len ∧
          (sendMss.val < row.agreed.send_mss.val → owes = true) ∧
          row1 = { row with
            owes := owes,
            incarnation.agreed := { row.agreed with send_mss := sendMss },
            incarnation.send_cold := { row.send_cold with path_mss := pathMss },
            incarnation.congestion := { row.congestion with
              cwnd := congestionWindow, mss := congestionMss },
            flight := stored } := by
      obtain ⟨pathMss, sendMss, congestionMss, owes,
        _, _, _, _, cmssLe, _, mssEq, _, window, shape⟩ := id written
      refine ⟨pathMss, sendMss, congestionMss, reduced.congestion.cwnd, row1.owes, row1.flight, mssEq,
        fun _ => window, cmssLe, window.cwnd_le, fun floor => window.mss_le_cwnd cmssLe floor, ?_, ?_,
        fun less => owesAfter (.inr (by rw [frame.afterShape, shape]; exact less)), ?_⟩
      · -- at SND.UNA = ISS + 1 a window of one SMSS stays one (new) SMSS: the window keeps
        -- its number of segments (`PathMtuWindow`)
        intro una small
        have synAcked : PathSynAcked row := by
          apply UScalar.eq_of_val_eq
          rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
            show (1#u64 : U64).val = 1 from rfl, ← una]
          have maxLimit := hf_i.max_lt_limit
          have limit : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
          rw [seq.FAR_val]
          exact (Nat.min_eq_left (by omega)).symm
        exact window.small_of_opening cmssLe (Or.inr synAcked) small
      · exact path_reduction_flight_slot written retry (hrows.slot_wf at_ row hslot).flight
          nativeEffect.2.2.2.2.1 (Nat.le_trans hf_i.una_le_next hf_i.next_le_max) flightAfter
      · rw [frame.afterShape, shape]
    obtain ⟨pathMss, sendMss, congestionMss, congestionWindow, owes, stored, mssEq, cutWindow,
      cutMssLe, cutCwndLe, cutFloor, cutOneSegment, storedWf, lowered, rowShape⟩ := finalRowShape
    have unchangedParts (part : TcpLayerTopFrame.Part)
        (kept : part ∉ [TcpLayerTopFrame.Part.agreed, .congestion]) :
        part.Same row row1 := by
      rw [rowShape]
      cases part
      case agreed => exact (kept (by simp)).elim
      case congestion => exact (kept (by simp)).elim
      case now => exact Nat.le_refl _
      case offerTs => rfl
      case probes => exact ⟨rfl, id⟩
      all_goals simp only [TcpLayerTopFrame.Part.Same, eq_self, and_self]
    have congestionWellFormed : CongestionWf row1.congestion row1.cc.cubic := by
      have oldCongestion := hf_i.congestion_wf
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, mssBound⟩ := nativeEffect
      have recoverRead : row1.congestion.recover = row.congestion.recover := by
        rw [rowShape]
      change row1.congestion.mss.val ≤ 65535 ∧
        seq.CYCLE.val ≤ row1.congestion.recover.val ∧
        row1.congestion.recover.val < seq.LIMIT.val
      rw [recoverRead]
      exact ⟨Nat.le_trans mssBound oldCongestion.1, oldCongestion.2⟩
    have generation : row1.generation = row.generation := by rw [rowShape]
    have batchLog : toHostLog (reductionTailBatch reported current) =
        (reductionTailTags reported current).map
          (HostEv.conn (slotRecordId at_ row)) := by
      cases current <;> rfl
    have quietTag (tag : Tagged Msg) (member : tag ∈ reductionTailTags reported current) :
        tag.ev.isOpen = false ∧ tag.ev.time = some t := by
      simp only [reductionTailTags, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at member
      rcases member with (rfl | rfl) | tail
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · obtain ⟨entry, member, rfl⟩ := List.mem_map.mp tail
        obtain ⟨record, _, rfl⟩ := List.mem_map.mp member
        exact ⟨rfl, rfl⟩
    have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws sClock final cs csNext
        (l ++ [.clockTick t]) (reductionTailBatch reported current) t
        at_ row row1 init incPath next := by
      refine
        { slot := selectedPath
          generation_eq := generation
          host_generation := by
            rw [TcpLayerStepClock.stepped_generation]; dsimp only [final]; split <;> rfl
          cs_nm := selected
          start_eq := rfl
          pair_eq := rfl
          carried_eq := rfl
          agreed_eq := rfl
          match0 := matchedPath
          at_row := ?_
          count := ?_
          other := ?_
          cs'_nm := ?_
          cs'_other := ?_
          quiet := ?_
          clk_le := ?_
          reports_owed := ?_ }
      · rw [finalRows, (hback_of row1).2 at_]
        simp
      · rw [finalRows, clockRows, (hback_of row1).1]
      · intro j other
        rw [finalRows, clockRows, (hback_of row1).2 j]
        simp [other]
      · exact Function.update_self _ _ _
      · intro recordId other
        simp [csNext, Function.update_apply, other]
      · intro event member
        rw [batchLog] at member
        obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp member
        exact ⟨tag, rfl, quietTag tag tagged⟩
      · have finalClock : final.clock = eff := by
          unfold final
          split <;> rfl
        rw [finalClock, heff]
        simp only [sClock, TcpLayerStepClock.stepped_clock, TcpLayerStepClock.effNow_val]
        omega
      · have clockReports : sClock.reports_owed = s.reports_owed := by
          simp only [sClock, TcpLayerStepClock.stepped_eq]
        rw [clockReports]
        intro owed
        unfold final
        split
        · rfl
        · exact owed
    have logSplit : l ++ reductionTailCalls reported current =
        (l ++ [.clockTick t]) ++ reductionTailBatch reported current := by
      unfold reductionTailCalls
      rw [← List.singleton_append, ← List.append_assoc]
    have batchReads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
        tcpEndpointConfig
        (toHostLog ((l ++ [.clockTick t]) ++ reductionTailBatch reported current)) csNext (tcpCookieTags cookieKey) := by
      rw [← logSplit]
      exact nextReads
    have changedPairs := TcpLayerTopFrameHost.changedPairs_of_same step pathRows.1
      (by rw [rowShape]) (by rw [rowShape])
    have finalFrame :
        final.key = s.key ∧ final.clock = eff ∧ final.owed = s.owed ∧
        final.owed_len = s.owed_len ∧ final.owed_start = s.owed_start ∧
        final.turn = s.turn ∧ final.deferred_mask = s.deferred_mask ∧
        final.deferred_at = s.deferred_at := by
      unfold final
      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨keyRead, clockRead, owedRead, owedLen, owedStart, turnRead,
      deferredMask, deferredAt⟩ := finalFrame
    have callTimes : ∀ event ∈ reductionTailCalls reported current,
        event.time = some t := by
      intro event member
      change event ∈ .clockTick t :: reductionTailBatch reported current at member
      rw [List.mem_cons] at member
      rcases member with rfl | member
      · rfl
      · obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp member
        exact (quietTag tag tagged).2
    have latest : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest
        (l ++ reductionTailCalls reported current) = t :=
      latest_append_const l (reductionTailCalls reported current) now
        (by simp [reductionTailCalls]) callTimes
    have postClock : ClockInv mem laws config key cookieKey deviceMtu final
        (l ++ reductionTailCalls reported current) := by
      refine hRel.clock_inv.frame [.log, .clock, .rows] ?_ ?_
      · clock_same
        case clockLe => rw [clockRead, heff]; exact Nat.le_max_left _ _
        case count => rw [step.count, clockRows]
        case resets =>
          rw [logSplit]
          exact fun before => (before.append (.of_none rfl)).append (.of_hosts _ _)
        case cookies => dsimp only [final]; split <;> rfl
        case cookieAckMtu => dsimp only [final]; split <;> rfl
        case deviceMtu => dsimp only [final]; split <;> rfl
        case cookieSentAt => dsimp only [final]; split <;> rfl
      · clock_rest
        case clock_lt_far => rw [clockRead, heff]; exact hRel.clock_inv.max_call_lt_far now
        case non_decreasing =>
          exact TcpLayerTopDataKept.nonDecreasing_append_at
            hRel.clock_inv.non_decreasing (Nat.le_max_right _ _) atCalls
        case clock_eq => rw [clockRead, latest, timeRead]
        case host_time_le =>
          intro event member time eventTime
          rw [reductionTailCallsLog, List.mem_append] at member
          rw [clockRead, ← timeRead]
          rcases member with old | appended
          · exact logTime event old time eventTime
          · obtain ⟨tag, member, rfl⟩ := List.mem_map.mp appended
            change tag.ev.time = some time at eventTime
            rw [(quietTag tag member).2] at eventTime
            exact Nat.le_of_eq (Option.some.inj eventTime).symm
        case row_now_le =>
          intro j otherRow slot
          have sameNow : row1.now = row.now := by rw [rowShape]
          rcases TcpLayerTopFrameHost.slot_after step j otherRow slot with
            ⟨_, rowRead⟩ | ⟨_, previousSlot⟩
          · rw [rowRead, sameNow]
            exact Nat.le_trans
              (clockedRel.clock_inv.row_now_le at_ row selectedPath) step.clk_le
          · exact Nat.le_trans
              (clockedRel.clock_inv.row_now_le j otherRow previousSlot) step.clk_le
        case row_ecn_hold_clock =>
          intro j otherRow slot
          rcases TcpLayerTopFrameHost.slot_after step j otherRow slot with
            ⟨_, rowRead⟩ | ⟨_, previousSlot⟩
          · rw [rowRead]
            exact (clockedRel.clock_inv.row_ecn_hold_clock at_ row selectedPath).of_frame
              (by rw [rowShape]) (fun h => by rw [rowShape] at h; exact h)
              (by rw [rowShape]) step.clk_le (fun _ => by rw [rowShape]) (by rw [rowShape])
          · exact (clockedRel.clock_inv.row_ecn_hold_clock j otherRow previousSlot).clock_mono
              step.clk_le
        case row_fresh_isn =>
          intro j otherRow slot
          rcases TcpLayerTopFrameHost.slot_after step j otherRow slot with
            ⟨_, rowRead⟩ | ⟨_, previousSlot⟩
          · rw [rowRead]
            exact (clockedRel.clock_inv.row_fresh_isn at_ row selectedPath).of_frame
              (by rw [rowShape]; exact id) (by rw [rowShape]) (by rw [rowShape]) (by rw [rowShape])
              (by rw [rowShape]) (by rw [rowShape]) step.clk_le
          · exact (clockedRel.clock_inv.row_fresh_isn j otherRow previousSlot).clock_mono
              step.clk_le
    have selectedLive : row.state ≠ .Closed := by
      intro closed
      simp only [closed, HasFourTuple] at hft
    have nextSyns :
        ourSyns next.proto = ourSyns incPath.proto ∧
        peerSyns next.proto = peerSyns incPath.proto ∧
        crossingSyns next.proto = crossingSyns incPath.proto := by
      change ourSyns (incAfterReductionTail reported current).proto = _ ∧
        peerSyns (incAfterReductionTail reported current).proto = _ ∧
        crossingSyns (incAfterReductionTail reported current).proto = _
      rw [reductionTailProto]
      exact TcpLayerTopDataGeneralGoSyns.syns_snoc_quiet _ _
        ⟨rfl, fun _ impossible => (emptyOptionNotSome impossible).elim⟩
    let pathEvent : Event := .pathMtuReduced t
      (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
    have pathQuiet : TcpProtoSpec.Progress.Quiet pathEvent := ⟨rfl, rfl⟩
    let suffix : List (Entry Msg) :=
      [.icmp t (tcpErroredOf e), .wire pathEvent] ++ congestionTail current
    have agreementRead : next.agreed = incPath.agreed := rfl
    obtain ⟨postMatch, entriesRead, sndRead, repliesRead⟩ :=
      tooBig_cut_postMatch (config := config) (key := key) e hrows at_ row reduced row1 hslot hft
        mtu qtl qihl path frame t incPath init reported current matchedPath congestionRead written
        nextRoom nextPending observedNow establishedTail nativeRecord
        pathMss sendMss congestionMss congestionWindow owes stored rowShape
        unchangedParts step nextSyns sent started notSynRecv
    have rowChecks :=
      path_reduction_row_checks step pathRows.1 rowShape hft selectedLive
        nextSyns congestionWellFormed storedWf postMatch
    have postRows : RowsInv mem laws config key cookieKey deviceMtu final csNext
        (l ++ reductionTailCalls reported current) := by
      rw [logSplit]
      exact TcpLayerTopFrameHostRows.rowsInv_after (way := by cases current <;> exact Or.inl rfl)
        step pathReads pathRows.1
        batchReads (logSplit ▸ postClock) rowChecks changedPairs
        selectedLive (fun _ => by rw [rowShape]) (by
          intro n x stamp member closes
          rw [batchLog] at member
          obtain ⟨item, present, same⟩ := List.mem_map.mp member
          obtain ⟨_, rfl⟩ := HostEv.conn.inj same
          simp only [reductionTailTags, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at present
          rcases present with (rfl | rfl) | tail
          · cases closes
          · cases closes
          · obtain ⟨entry, entryPresent, rfl⟩ := List.mem_map.mp tail
            obtain ⟨record, _, rfl⟩ := List.mem_map.mp entryPresent
            cases closes)
    have owedLog : owedState (l ++ reductionTailCalls reported current) = owedState l := by
      unfold owedState
      rw [owedFrom_append]
      cases current <;> cases owedFrom OwedState.empty l <;> rfl
    have reportLog : pendingReports (l ++ reductionTailCalls reported current) =
        pendingReports l := by
      unfold pendingReports
      rw [pendingReportsFrom_append]
      cases current <;> cases pendingReportsFrom [] l <;> rfl
    have postKept : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
        (l ++ reductionTailCalls reported current)
        (h ++ [.below (.Upward (.Error p e))]) := by
      apply kept_after_path_reduction hRel.kept p e (slotRecordId at_ row) t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)) incPath.pair current
      change (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Allowed
        (l ++ reductionTailCalls reported current)
      refine ⟨⟨csNext, nextReads, postRows.timers_kept⟩,
        by rw [owedLog]; exact hRel.kept.allowed.2.1,
        by rw [reportLog]; exact hRel.kept.allowed.2.2.1,
        postClock.non_decreasing,
        unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1
          (by cases current <;> simp [reductionTailCalls, reductionTailBatch,
            reductionTailTags, congestionTail]),
        hostChallengeThrottleOk_without_host_limit rfl,
      pathAndReceiveOk_append hRel.kept.allowed.2.2.2.2.2.2
        (by cases current <;> simp [reductionTailCalls, reductionTailBatch,
            reductionTailTags, congestionTail, CallsEv.sizeQuiet])⟩
    have oldActive := TcpLayerTopFrameHost.active_before step selectedLive
    have beforeChecks :=
      path_reduction_not_before_checks step pathNotBefore oldActive livePath rowShape keepsOwes
    have postBefore : NotBeforeInv deviceMtu mem laws final csNext
        (l ++ reductionTailCalls reported current) := by
      rw [logSplit]
      exact TcpLayerTopFrameHostDue.notBefore_after step pathRows.1 pathNotBefore beforeChecks
    have clockSlot (i : Usize) (c : conn.Conn Bf Rn) :
        SlotSome mem sClock i c ↔ SlotSome mem s i c := by
      unfold SlotSome
      rw [clockRows]
    have newSlot := TcpLayerTopFrameHost.slot_at step
    have finalAdvice : final.advice_owed = s.advice_owed := by
      unfold final
      split <;> rfl
    have finalReportsOff : final.reports_owed = false → s.reports_owed = false := by
      unfold final
      split
      · intro impossible
        cases impossible
      · exact id
    have postQueue : HostQueueInv mem laws final (l ++ reductionTailCalls reported current) :=
      path_reduction_queue hRel.host_queue step hslot newSlot clockSlot rowShape owedRead
        owedLen owedStart deferredMask deferredAt finalAdvice finalReportsOff owedLog reportLog
    have dueAck : TcpLayerTopFrameHostDue.NoNewAck incPath next :=
      no_new_ack_after_path_reduction (reductionTailProto reported current) rfl
    have dueChecks :=
      path_reduction_due_checks step pathDue oldActive selectedPath
        rowShape keepsOwes lowered repliesRead sndRead dueAck
        (TcpLayerLetGo.answered_kept entriesRead (by cases current <;> simp [suffix, congestionTail])
          (by rw [sndRead]; exact fun _ => id))
        (by
          rw [show entries next.log = _ from reductionTailEntries reported current, List.append_assoc]
          exact (pathDue.window_waits at_ row incPath oldActive).host pathRows.1
            (clockedRel.clock_inv.row_now_le at_ row selectedPath) oldActive
            (by cases current <;> simp [congestionTail, WaitQuiet])
            (by cases current <;> simpa [congestionTail, Entry.time, Event.time] using (steppedClock.trans timeRead.symm).le))
    have postDue : DueInv deviceMtu mem laws final csNext (l ++ reductionTailCalls reported current) := by
      rw [logSplit]
      exact TcpLayerTopFrameHostDue.due_after step pathRows.1 pathDue dueChecks
    have postRel : TcpTopRel mem laws config key cookieKey deviceMtu final
        (l ++ reductionTailCalls reported current)
        (h ++ [.below (.Upward (.Error p e))]) := by
      refine
        { kept := postKept
          clock_inv := postClock
          host_queue := postQueue
          witness := ⟨csNext, nextReads, postRows, postBefore, postDue⟩
          only_logged := ?_
          opened := ?_ }
      · rw [reductionTailCallsLog]
        exact clockedRel.only_logged.append
          (path_reduction_keeps_lifecycle (tcpErroredOf e) (slotRecordId at_ row) t
            (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
            (Nat.le_trans (by decide) (Nat.le_max_right _ _)) incPath.pair current).1
      · rw [reductionTailCallsLog]
        exact clockedRel.opened.append
          (path_reduction_keeps_lifecycle (tcpErroredOf e) (slotRecordId at_ row) t
            (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
            (Nat.le_trans (by decide) (Nat.le_max_right _ _)) incPath.pair current).2
    have tailRecords (vars : Option CongestionVars)
        (hvars : vars.isSome = true → established incPath.agreed incPath.proto = true)
        (oldRecords : TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) row incPath) :
        TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) row1
          (incAfterReductionTail reported vars) := by
      let noted : Inc Msg :=
        { incPath with own := incPath.own ++ [.entry (.icmp t (tcpErroredOf e))] }
      have notedLog : entries noted.log = entries incPath.log ++ [.icmp t (tcpErroredOf e)] := by
        change entries (incPath.carried ++
          (incPath.own ++ [Ev.entry (.icmp t (tcpErroredOf e))])) = _
        rw [← List.append_assoc]
        exact TcpLayerTopRecoverable.entries_append incPath.log
          [Ev.entry (.icmp t (tcpErroredOf e))]
      have notedRecords : TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) row noted :=
        rowRecords_of_icmp_note row.changed row.soft_error row.reports oldRecords rfl
          (Or.inl ⟨t, tcpErroredOf e, rfl⟩) rfl notedLog (fun _ _ h => nomatch h)
      have cutRecords : TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) row1
          (incAfterReduction reported) :=
        rowRecords_of_path_cut (t := t)
          (n := flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
          notedRecords rowShape mssEq rfl
          (by rw [incAfterReductionEntries, notedLog]; simp [reductionLog])
          (pathRowAfterReduction reported written (incAfterReduction reported) []
            (by rw [incAfterReductionEntries, List.append_nil]) (by simp))
          cutWindow cutMssLe cutCwndLe
          (cut_cmss_pos _ _ _ _ pathCong hft mtu qtl qihl path
            (congrArg (·.mss) congestionRead) (by rw [rowShape]))
          cutFloor cutOneSegment
          (fun he => by rw [he] at sent; exact Nat.lt_irrefl _ sent)
      cases vars with
      | none =>
        have same : incAfterReductionTail reported none = incAfterReduction reported := by
          show ({ incAfterReduction reported with
            own := (incAfterReduction reported).own ++ [] } : Inc Msg) = _
          rw [List.append_nil]
        rw [same]
        exact cutRecords
      | some vars =>
        exact rowRecords_of_icmp_note row1.changed row1.soft_error row1.reports cutRecords
          rfl (Or.inr (Or.inr ⟨t, vars, rfl⟩)) rfl
          (by rw [reductionTailEntries, incAfterReductionEntries]; rfl)
          (fun _ _ _ => by
            -- an established log is in no SYN state (`phase_eq`)
            have hph := matchedPath.phase_eq
            have hsync : phase incPath.agreed incPath.proto = .synchronized := by
              unfold phase; simp [hvars rfl]
            rw [hsync] at hph
            have hst : row1.state = row.state := by rw [rowShape]
            rw [hst]
            constructor
            · intro hs; simp only [rowPhase, hs] at hph; split at hph <;> cases hph
            · intro hs; simp only [rowPhase, hs] at hph; cases hph)
    have retainedDeadline : OrphanDeadlineStep row row1 incPath next := by
      intro before released waiting
      have prior := before (by rwa [rowShape] at released) (by rwa [rowShape] at waiting)
      have oldWaiting := (TcpLayerTopDataGeneralGoTakesText.finWait2_record matchedPath
        (by rwa [rowShape] at waiting)).1
      have suffixEq : suffix = .icmp t (tcpErroredOf e) :: .wire pathEvent :: congestionTail current := rfl
      have logEq := entriesRead.trans (congrArg (entries incPath.log ++ ·) suffixEq)
      refine TcpLayerTopTimersTickCloseRow.OrphanDeadlineMatches.append_input_live prior logEq agreementRead rfl ?_ postMatch.not_ended
        (by rw [rowShape]) (by rw [rowShape])
      intro count later _
      rw [logEq, agreementRead, List.take_append, List.take_of_length_le (Nat.le_of_lt later),
        TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
      have positive : 0 < count - (entries incPath.log).length := by omega
      cases size : count - (entries incPath.log).length with
      | zero => rw [size] at positive; exact (Nat.lt_irrefl 0 positive).elim
      | succ n =>
        cases n with
        | zero =>
          change finWait2 incPath.agreed (incPath.proto ++ proj [.icmp t (tcpErroredOf e)]) = true
          have quiet : proj ([.icmp t (tcpErroredOf e)] : List (Entry Msg)) = [] := rfl
          rw [quiet, List.append_nil]
          exact oldWaiting
        | succ n =>
          have quietTail : proj ((congestionTail current).take n) = [] :=
            TcpLayerTopHandshakeListenSynTrace.proj_take_nil (tr := congestionTail current)
              (by cases current <;> rfl) n
          change finWait2 incPath.agreed
            (incPath.proto ++ pathEvent :: proj ((congestionTail current).take n)) = true
          rw [quietTail]
          simpa only [finWait2, TcpProtoSpec.Progress.activeClose_quiet pathQuiet,
            TcpProtoSpec.Progress.ourFinAcked_quiet pathQuiet, TcpProtoSpec.Progress.peerFinSeq_quiet pathQuiet]
            using oldWaiting
    have retainedRetry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [incPath]) →
        TcpLayerPathRetry.RowRetry (runsLaw laws) row1 (init ++ [next]) := fun old =>
      path_reduction_row_retry old written frame retry (hrows.slot_wf at_ row hslot).flight.bounds
        (fun arms => (armed_path_facts pathReads pathRows.1 selectedPath selected matchedPath
          pathCong hft livePath path written arms).1)
        agreementRead entriesRead sndRead
        (fun entry member => by
          obtain ⟨record, _, rfl⟩ := List.mem_map.mp member
          rfl)
    have cutStep : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs final
        (l ++ reductionTailCalls reported current) :=
      ⟨csNext, nextReads, postRows, postBefore, postDue, fun hold =>
        TcpLayerTopRowsInvPlus.recordsInv_after step
          (TcpLayerTopRowsInvPlus.recordsInv_of_rows_eq hold clockRows)
          (tailRecords current establishedTail.mpr ((hold.records at_ row hslot).last incPath lastPath))
          retainedDeadline retainedRetry
          (fun _ => .of_four (by rw [rowShape]; exact hft))
          (expiry := fun expiry => expiry.frame_entries (by rw [rowShape]) (by rw [rowShape])
            entriesRead agreementRead (TcpLayerSynExpiry.activeOpen_frame entriesRead (by
              cases current <;> rfl))
            (by cases current <;> simp [suffix, congestionTail, TcpLayerSynExpiry.Arm])
            (congrArg RtoState.rto (by
              rw [show entries incPath.log ++ suffix =
                ((entries incPath.log ++ [.icmp t (tcpErroredOf e)]) ++ [.wire pathEvent]) ++
                  congestionTail current by simp [suffix, List.append_assoc]]
              exact rtoAfter_path_reduction _ _ _ _ _ _ _)))⟩
    refine ⟨.Done, final, harr_of final reportRun, trivial, Or.inl
      ⟨reductionTailCalls reported current, ⟨postRel, cutStep⟩, atCalls, ?_,
        (fun impossible => by cases impossible),
        (fun _ impossible => by cases impossible)⟩⟩
    · have newClock : final.clock.val ≤ t := by
        have finalClock : final.clock = eff := by
          unfold final
          split <;> rfl
        exact Nat.le_of_eq ((congrArg UScalar.val finalClock).trans timeRead.symm)
      have oldClock : sClock.clock.val ≤ t := step.clk_le.trans newClock
      intro recoverable
      change (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable
        (l ++ reductionTailCalls reported current) t
      rw [logSplit]
      exact onTime_path_reduction clockedRel pathReads pathRows.1 oldActive selected
        (reductionTailProto reported current) rfl oldClock newClock
        (fun recordId present => (TcpLayerTopFrameHost.names_after step recordId).mp present)
        (logSplit ▸ postRel) batchReads (logSplit ▸ postRows)
        (onTime recoverable)
  · rcases retry with ⟨noRetry, capped⟩ | ⟨arms, _⟩
    · exact arrive_icmp_no_reduce_branch now eff p e at_ row reduced row1 row_mut_back tb
        msg v6 mtu qseq pos qtl qihl hRel hreadsW hrows hnbW hdueW hrec heff
        (harr_of final reportRun) hslot hft hproto6 hqpair_row hqseq_spec rfl
        selectedFamily.symm hmsg controlBounds hreading hlift huna_le hpos_lt
        (fun ipv4 => (legacyQuote ipv4).1) (fun ipv4 => (legacyQuote ipv4).2)
        path cut noRetry capped (hback_of row1)
    · obtain ⟨init, selected⟩ := List.getLast?_eq_some_iff.mp lastPath
      exact (cut (armed_path_cut pathReads pathRows.1 selectedPath selected matchedPath pathCong hft
        livePath path arms config.receive_bytes key)).elim

end TcpLayerTopHandshakeArriveIcmpEnd
