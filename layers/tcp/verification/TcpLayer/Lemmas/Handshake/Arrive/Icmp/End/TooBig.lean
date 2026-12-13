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
  have keepsOwes := nativeEffect.2.2.2.2.2.2.2.2.2.1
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
  have clockRead : (TcpLayerStepClock.stepped s now).clock.val = eff.val := by
    rw [TcpLayerStepClock.stepped_clock, TcpLayerStepClock.effNow_val, heff]
    exact Nat.max_comm _ _
  have started : phase incPath.agreed incPath.proto ≠ .start := by
    rw [matchedPath.phase_eq]
    cases state : row.state <;>
      simp [rowPhase, state, HasFourTuple, sent] at hft ⊢
  have logTime : ∀ event ∈ toHostLog (l ++ [.clockTick t]), ∀ time,
      event.time = some time → time ≤ t := by
    intro event member time read
    rw [timeRead, ← clockRead]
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
  have congestionAfterReduction (reported : U32)
      (written : PathMtuWrite row reduced reported.val
        (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row))
      (establishedRow : established incPath.agreed incPath.proto = true) :
      ∃ current, CongestionRecordOk (tcpLocalConfigOf config.receive_bytes deviceMtu key)
        net incPath.agreed
        (entries incPath.log ++ [.icmp t (tcpErroredOf e),
          .wire (.pathMtuReduced t
            (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))]) current ∧
        current.cwnd = row1.congestion.cwnd.val ∧
        current.ssthresh = row1.congestion.ssthresh.val ∧
        current.smss = row1.congestion.mss.val := by
    obtain ⟨⟨previous, seen, oldWindow, oldThreshold, oldMss⟩, _⟩ :=
      matchedPath.cong_sync hft establishedRow
    obtain ⟨_, _, _, _, _, _, _, _, sameMss, _, window, threshold, mss⟩ := nativeEffect
    have routes := TcpLayerTopRouteFree.routeFree_of_kept
      clockedRel.kept.below clockedRel.kept.above pathReads
      matchedPath.in_names incPath recorded
    have notSynSent := TcpLayerTopTimersTickRecordInputs.not_synSent_of_established
      matchedPath establishedRow
    have cap := TcpLayerTopRowPathNative.RowPathCong.cap_after_write
      matchedPath pathCong routes hft livePath notSynSent establishedRow
      config.receive_bytes key net networkRead written t (tcpErroredOf e)
    let current : CongestionVars :=
      { previous with
        cwnd := row1.congestion.cwnd.val,
        ssthresh := row1.congestion.ssthresh.val,
        smss := row1.congestion.mss.val }
    refine ⟨current, ?_, rfl, rfl, rfl⟩
    exact congestion_record_after_path_reduction
      (tcpLocalConfigOf config.receive_bytes deviceMtu key) net incPath.agreed
      (entries incPath.log) t
      (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)) (tcpErroredOf e)
      previous current seen
      (by simpa only [current, oldWindow] using window (notSynRecv establishedRow))
      (by simpa only [current, oldThreshold, threshold] using
        Nat.le_refl row.congestion.ssthresh.val)
      (by simpa only [current, sameMss] using cap)
      (by simpa only [current, oldMss] using mss)
  let reductionLog (reported : U32) :=
    entries incPath.log ++ [.icmp t (tcpErroredOf e),
      .wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))]
  let incAfterReduction (reported : U32) : Inc Msg :=
    { incPath with own := incPath.own ++ [.entry (.icmp t (tcpErroredOf e)),
      .entry (.wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))))] }
  have incAfterReductionEntries (reported : U32) :
      entries (incAfterReduction reported).log = reductionLog reported := by
    change entries (incPath.carried ++ (incPath.own ++ _)) = _
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
    rfl
  have incAfterReductionOk (reported : U32)
      (traced : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
        tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt)) :
      (incAfterReduction reported).Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
        tcpEndpointConfig pathOffer pathHanded := by
    refine ⟨net, networkRead, ?_, ?_⟩
    · intro entry member
      change entry ∈ incPath.own ++ [_, _] at member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with old | rfl | rfl
      · exact eventOk entry old
      · trivial
      · trivial
    · change EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
        tcpEndpointConfig incPath.agreed (entries (incAfterReduction reported).log)
        incPath.start.isReopened pathOffer pathHanded _
      rw [incAfterReductionEntries]
      exact_flag traced
  have pathRowAfterReduction (reported : U32)
      (written : PathMtuWrite row reduced reported.val
        (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row))
      (inc' : Inc Msg) (tail : List (Entry Msg))
      (logged : entries inc'.log = reductionLog reported ++ tail)
      (neutral : ∀ entry ∈ tail, ∀ time limit,
        entry ≠ .wire (.pathMtuReduced time limit) ∧
        entry ≠ .wire (.pathMtuConfirmed time limit)) :
      TcpLayerTopRowPath.RowPathCong deviceMtu row1 inc' := by
    have floor := path_mtu_preserves_floor
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      mtu qtl qihl path (pathCong.path_floor hft)
    apply cappedPath inc'
    refine TcpLayerTopRowPathNative.RowPathCong.of_write pathCong written
      (by scalar_tac) (fun _ => floor) ?_
    intro rb key
    unfold TcpLayerTopRowPath.cfgPath
    change pathLimit _ (proj (entries inc'.log)) =
      min (pathLimit _ (proj (entries incPath.log)))
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
    rw [logged]
    simpa only [reductionLog, List.cons_append, List.nil_append, List.append_assoc] using
      TcpLayerTopRowPath.pathLimit_proj_append_reduced
        ((tcpLocalConfigOf rb deviceMtu key).pathVersion (TcpLayerTopRowPath.rowIpVersion row))
        (entries incPath.log) [.icmp t (tcpErroredOf e)] tail t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
        (by
          intro entry member time limit
          rw [List.mem_singleton] at member
          subst entry
          constructor <;> intro incompatible <;> cases incompatible)
        neutral
  have reducingTrace
      (cut : min reduced.send_cold.path_mss.val pathCap <
        min row.send_cold.path_mss.val pathCap) :
      ∃ reported : U32,
        PathMtuWrite row reduced reported.val
          (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row) ∧
        EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
          tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt) ∧
        NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
          (reductionLog reported) incPath.start.isReopened (incPath.own.any Ev.isRebuilt) := by
    have ipHeader : TcpLayerTopRowPathNative.rowIpHeader row = if v6 then 40 else 20 := by
      cases network : row.ends.network with
      | V4 _ _ =>
        have family : v6 = false := by
          simpa only [network, quotedNetworkIpv6] using selectedFamily.symm
        simp [TcpLayerTopRowPathNative.rowIpHeader, TcpLayerTopRowPath.rowIpVersion,
          network, family]
      | V6 _ _ =>
        have family : v6 = true := by
          simpa only [network, quotedNetworkIpv6] using selectedFamily.symm
        simp [TcpLayerTopRowPathNative.rowIpHeader, TcpLayerTopRowPath.rowIpVersion,
          network, family]
    by_cases zero : mtu = 0#u32
    · have ipv4 : v6 = false := by
        cases family : v6
        · rfl
        · exfalso
          apply below
          simp only [family, ↓reduceIte, zero]
          rewrite [icmp.MTU_MIN_V6_eq]
          decide
      have header : TcpLayerTopRowPathNative.rowIpHeader row = 20 := by
        simpa only [ipv4, Bool.false_eq_true, ↓reduceIte] using ipHeader
      obtain ⟨reported, _, written, nextTrace, nextPending⟩ :=
        legacyTrace ipv4 zero cut
      exact ⟨reported, by simpa only [header] using written,
        by simpa only [reductionLog, header] using nextTrace,
        by simpa only [reductionLog, header] using nextPending⟩
    · obtain ⟨written, nextTrace, nextPending⟩ := explicitTrace zero cut
      exact ⟨mtu, written, by simpa only [reductionLog, ipHeader] using nextTrace,
        by simpa only [reductionLog, ipHeader] using nextPending⟩
  have traceAfterReduction (reported : U32)
      (written : PathMtuWrite row reduced reported.val
        (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row))
      (establishedRow : established incPath.agreed incPath.proto = true)
      (pathTrace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
        tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt))
      (pathPending : NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
        (reductionLog reported) incPath.start.isReopened (incPath.own.any Ev.isRebuilt)) :
      ∃ current : CongestionVars,
        current.cwnd = row1.congestion.cwnd.val ∧
        current.ssthresh = row1.congestion.ssthresh.val ∧
        current.smss = row1.congestion.mss.val ∧
        EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
          tcpEndpointConfig incPath.agreed
          (reductionLog reported ++ [.congestion t current]) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt) ∧
        NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
          (reductionLog reported ++ [.congestion t current]) incPath.start.isReopened (incPath.own.any Ev.isRebuilt) := by
    obtain ⟨current, conformance, cwnd, ssthresh, smss⟩ :=
      congestionAfterReduction reported written establishedRow
    obtain ⟨⟨previous, seen, oldWindow, _, _⟩, _⟩ :=
      matchedPath.cong_sync hft establishedRow
    obtain ⟨_, _, _, _, _, _, _, _, _, _, window, _, _⟩ := nativeEffect
    exact ⟨current, cwnd, ssthresh, smss,
      path_reduction_congestion_trace (tcpLocalConfigOf config.receive_bytes deviceMtu) key net
        0 tcpEndpointConfig incPath.agreed (entries incPath.log)
        incPath.start.isReopened t (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
        (tcpErroredOf e) previous current seen
        (by simpa only [cwnd, oldWindow] using window (notSynRecv establishedRow))
        traceTime conformance pathTrace pathPending⟩
  let congestionTail (current : Option CongestionVars) : List (Entry Msg) :=
    current.toList.map (Entry.congestion t)
  have neutralCongestionTail (current : Option CongestionVars) :
      proj (congestionTail current) = [] := by
    cases current <;> rfl
  let incAfterReductionTail (reported : U32) (current : Option CongestionVars) : Inc Msg :=
    { incAfterReduction reported with
      own := (incAfterReduction reported).own ++ (congestionTail current).map Ev.entry }
  have reductionTailEntries (reported : U32) (current : Option CongestionVars) :
      entries (incAfterReductionTail reported current).log =
        reductionLog reported ++ congestionTail current := by
    change entries ((incAfterReduction reported).carried ++
      ((incAfterReduction reported).own ++ (congestionTail current).map Ev.entry)) = _
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append,
      show entries ((incAfterReduction reported).carried ++
        (incAfterReduction reported).own) = reductionLog reported from
          incAfterReductionEntries reported]
    cases current <;> rfl
  have reductionKeepsReopens (reported : U32) (current : Option CongestionVars)
      (init : List (Inc Msg))
      (selected : cs (slotRecordId at_ row) = init ++ [incPath])
      (pathTrace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
        tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt)) :
      IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
        (init ++ [incAfterReductionTail reported current]) := by
    let notice : Entry Msg := .icmp t (tcpErroredOf e)
    let reduction : Entry Msg := .wire (.pathMtuReduced t
      (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))
    let noted := extendLast incPath (.entry notice)
    have pathInc : extendLast noted (.entry reduction) = incAfterReduction reported := by
      simp [noted, notice, reduction, extendLast, incAfterReduction, List.append_assoc]
    have reopens := record.2.2.2.1
    have linked := record.2.1
    have pairs := record.2.2.1
    rw [selected] at reopens linked pairs
    have linkedNoted : Linked none ((init ++ [noted]).map Inc.toConn) := by
      simp only [List.map_append, List.map_singleton] at linked ⊢
      exact TcpLayerTopHandshakeHostLog.linked_snoc_own_extend none
        (init.map Inc.toConn) incPath.toConn (.entry notice) linked
    have pairsNoted : PairsLinked (init ++ [noted]) :=
      TcpLayerTopHandshakeHostLog.pairsLinked_snoc_own_extend init incPath (.entry notice) pairs
    have next : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
        (init ++ [extendLast noted (.entry reduction)]) := by
      apply TcpLayerTopTimersTickShared.incReopens_extendLast
        (e := reduction)
        (incReopens_append_quiet init incPath notice rfl reopens)
        linkedNoted pairsNoted
      · intro ev read
        change some (.pathMtuReduced t _) = some ev at read
        cases read
        constructor <;> intro segment incompatible <;> cases incompatible
      · intro time incompatible
        cases incompatible
      · intro nextNet read
        have same := Option.some.inj (read.symm.trans networkRead)
        subst nextNet
        rw [pathInc]
        change ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 incPath.agreed
          (proj (entries (incAfterReduction reported).log))
        rw [incAfterReductionEntries]
        exact pathTrace.2.2.2.2.1
    rw [pathInc] at next
    cases current with
    | none => simpa only [incAfterReductionTail, congestionTail, Option.toList_none,
        List.map_nil, List.append_nil] using next
    | some current =>
      exact incReopens_append_quiet init (incAfterReduction reported)
        (.congestion t current) rfl next
  have reductionKeepsHostRecord (reported : U32) (current : Option CongestionVars)
      (init : List (Inc Msg)) (aw : Option (Lookup.Awaits Address)) :
      let next := incAfterReductionTail reported current
      stateOf (init ++ [next]) (totalOwn init + next.own.length) aw =
        ⟨[incPath.pair], []⟩ := by
    let next := incAfterReductionTail reported current
    obtain ⟨_, _, _, _, _, _, _, _, endedEq, _, _, phaseEq⟩ :=
      path_reduction_protocol_fields incPath.agreed (entries incPath.log)
        (congestionTail current) t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)) (tcpErroredOf e)
        (neutralCongestionTail current)
    have live : ended next.proto = false := by
      change ended (proj (entries (incAfterReductionTail reported current).log)) = false
      rw [reductionTailEntries]
      exact endedEq.trans matchedPath.not_ended
    have nonStart : phase next.agreed next.proto ≠ .start := by
      change phase incPath.agreed
        (proj (entries (incAfterReductionTail reported current).log)) ≠ .start
      rw [reductionTailEntries]
      exact fun atStart => started (phaseEq.symm.trans atStart)
    exact state_at_end_of_live_record init next aw live nonStart
  let reductionTailTags (reported : U32) (current : Option CongestionVars) : List (Tagged Msg) :=
    [⟨some incPath.pair, none, .entry (.icmp t (tcpErroredOf e))⟩,
      ⟨none, none, .entry (.wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))))⟩] ++
      (congestionTail current).map (fun entry => ⟨none, none, .entry entry⟩)
  have reductionHostReads (reported : U32) (current : Option CongestionVars)
      (init : List (Inc Msg))
      (selected : cs (slotRecordId at_ row) = init ++ [incPath])
      (pathTrace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
        tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt))
      (nextOk : (incAfterReductionTail reported current).Ok
        (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig pathOffer pathHanded) :
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [.clockTick t]) ++ (reductionTailTags reported current).map
          (HostEv.conn (slotRecordId at_ row)))
        (Function.update cs (slotRecordId at_ row)
          (init ++ [incAfterReductionTail reported current])) (tcpCookieTags cookieKey) := by
    let tags := reductionTailTags reported current
    let notice : Entry Msg := .icmp t (tcpErroredOf e)
    let reduction : Entry Msg := .wire (.pathMtuReduced t
      (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))
    have shape : TcpLayerTopDataOnTime.extendOwn incPath (tags.map Tagged.ev) =
        incAfterReductionTail reported current := by
      cases current <;> simp [TcpLayerTopDataOnTime.extendOwn, tags,
        reductionTailTags, incAfterReductionTail, incAfterReduction,
        congestionTail, List.append_assoc]
    have prefixLive (tail : List (Entry Msg)) (neutral : proj tail = []) :
        let protocol := proj (entries incPath.log ++ [notice, reduction] ++ tail)
        ended protocol = false ∧ phase incPath.agreed protocol ≠ .start := by
      obtain ⟨_, _, _, _, _, _, _, _, endEq, _, _, phaseEq⟩ :=
        path_reduction_protocol_fields incPath.agreed (entries incPath.log) tail t
          (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)) (tcpErroredOf e) neutral
      exact ⟨endEq.trans matchedPath.not_ended,
        fun atStart => started (phaseEq.symm.trans atStart)⟩
    have tagged (event : Tagged Msg) (member : event ∈ tags) :
        event = ⟨some incPath.pair, none, .entry notice⟩ ∨
        event = ⟨none, none, .entry reduction⟩ ∨
        ∃ c, event = ⟨none, none, .entry (.congestion t c)⟩ := by
      cases current with
      | none =>
        simp only [tags, reductionTailTags, congestionTail, Option.toList_none,
          List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at member
        exact member.elim Or.inl (fun next => Or.inr (Or.inl next))
      | some c =>
        simp only [tags, reductionTailTags, congestionTail, Option.toList_some,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with first | second | third
        · exact Or.inl first
        · exact Or.inr (Or.inl second)
        · exact Or.inr (Or.inr ⟨c, third⟩)
    let readsOf (next : Inc Msg) :=
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [.clockTick t]) ++ tags.map
          (HostEv.conn (slotRecordId at_ row)))
        (Function.update cs (slotRecordId at_ row) (init ++ [next])) (tcpCookieTags cookieKey)
    change readsOf (incAfterReductionTail reported current)
    suffices reads : readsOf (TcpLayerTopDataOnTime.extendOwn incPath (tags.map Tagged.ev)) from
      (congrArg readsOf shape).mp reads
    unfold readsOf
    refine TcpLayerTopDataGeneralGoReadsAppend.hostReads_append_live pathReads
      (notRebuilt := fun x hx en h => by
        rcases tagged x hx with rfl | rfl | ⟨_, rfl⟩ <;> cases h)
      matchedPath.in_names selected (t := t) (xs := tags) (by simp [tags, reductionTailTags])
      logTime ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro event member
      rcases tagged event member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
    · intro event member
      rcases tagged event member with rfl | rfl | ⟨_, rfl⟩
      · exact ⟨fun _ eq => Option.some.inj eq.symm, fun _ => rfl,
          ⟨fun _ _ _ eq => (emptyOptionNotSome eq).elim, trivial⟩⟩
      · exact ⟨fun _ eq => (emptyOptionNotSome eq).elim, fun eq => Bool.noConfusion eq,
          ⟨fun _ _ _ eq => (emptyOptionNotSome eq).elim, trivial⟩⟩
      · exact ⟨fun _ eq => (emptyOptionNotSome eq).elim, fun eq => Bool.noConfusion eq,
          ⟨fun _ _ _ eq => (emptyOptionNotSome eq).elim, trivial⟩⟩
    · intro event member
      rcases tagged event member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
    · intro event member
      rcases tagged event member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
    · intro first hfirst
      simp only [tags, reductionTailTags, List.cons_append, List.head?_cons,
        Option.some.injEq] at hfirst
      subst first
      refine ⟨incPath.pair, hproto6, ?_, ?_, fun _ eq => Option.some.inj eq.symm⟩
      · rw [← matchedPath.pair_eq hft]
        exact hqpair_row
      · unfold Holds
        rw [← matchedPath.pair_eq hft]
        rw [recordAt_tcb pathReads pathRows.1 selectedPath hft]
    · intro event member _ _
      cases current <;>
        simp only [tags, reductionTailTags, congestionTail, Option.toList_none,
          Option.toList_some, List.map_nil, List.map_cons, List.cons_append,
          List.nil_append, List.tail_cons, List.mem_cons, List.not_mem_nil,
          or_false] at member <;>
        first | subst event; trivial | rcases member with rfl | rfl <;> trivial
    · intro length bounded
      have small : length ≤ 3 := by
        cases current <;> simp [tags, reductionTailTags, congestionTail] at bounded <;> omega
      have cases : length = 0 ∨ length = 1 ∨ length = 2 ∨ length = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      · simp only [List.take_zero, List.append_nil]
        exact ⟨matchedPath.not_ended, started⟩
      · change ended (proj (entries (incPath.log ++ [.entry notice]))) = false ∧
          phase incPath.agreed (proj (entries (incPath.log ++ [.entry notice]))) ≠ .start
        rw [TcpLayerTopRecoverable.entries_append, TcpLayerTopDataRfc.proj_append]
        rw [show proj (entries ([.entry notice] : List (Ev Msg))) = [] from rfl,
          List.append_nil]
        exact ⟨matchedPath.not_ended, started⟩
      · change ended (proj (entries (incPath.log ++ [.entry notice, .entry reduction]))) = false ∧
          phase incPath.agreed
            (proj (entries (incPath.log ++ [.entry notice, .entry reduction]))) ≠ .start
        rw [TcpLayerTopRecoverable.entries_append,
          show entries ([.entry notice, .entry reduction] : List (Ev Msg)) =
            [notice, reduction] from rfl]
        simpa only [List.append_nil] using prefixLive [] rfl
      · cases current with
        | none => simp [tags, reductionTailTags, congestionTail] at bounded
        | some current =>
          change ended (proj (entries
                (incPath.log ++ [.entry notice, .entry reduction, .entry (.congestion t current)]))) =
              false ∧ phase incPath.agreed (proj (entries
                (incPath.log ++ [.entry notice, .entry reduction, .entry (.congestion t current)]))) ≠
                .start
          rw [TcpLayerTopRecoverable.entries_append,
            show entries ([.entry notice, .entry reduction, .entry (.congestion t current)] :
              List (Ev Msg)) = [notice, reduction, .congestion t current] from rfl]
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            prefixLive [.congestion t current] rfl
    · exact pathRows.1.handOffs_complete
    · apply TcpLayerTopRecoverable.HandoffIssChange.of_eq
      rw [shape]
      change (sndState incPath.agreed (proj (entries (incAfterReductionTail reported current).log))).iss = _
      rw [reductionTailEntries]
      exact congrArg SndState.iss
        (path_reduction_protocol_fields incPath.agreed (entries incPath.log) (congestionTail current)
          t (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)) (tcpErroredOf e)
          (neutralCongestionTail current)).1
    · rw [shape]
      let nm := slotRecordId at_ row
      let next := incAfterReductionTail reported current
      let csNext := Function.update cs nm (init ++ [next])
      have record := pathReads.1 nm matchedPath.in_names
      have updated : csNext nm = init ++ [next] := Function.update_self _ _ _
      have length : (subLog nm (toHostLog (l ++ [.clockTick t]))).length =
          TcpLayerTopRecoverable.total init + incPath.own.length := by
        have flat := congrArg List.length record.ownEvents
        rw [selected] at flat
        simpa [TcpLayerTopRecoverable.total] using flat
      have extension : TcpLayerTopTimersTickReads.extendMany incPath (tags.map Tagged.ev) = next := shape
      have frame (i n : Nat) :
          (TcpProtoSpec.HostForm.current (csNext n) (subLog n ((toHostLog (l ++ [.clockTick t])).take i)).length).map TcpLayerTopRecoverable.key =
          (TcpProtoSpec.HostForm.current (cs n) (subLog n ((toHostLog (l ++ [.clockTick t])).take i)).length).map TcpLayerTopRecoverable.key := by
        by_cases named : n = nm
        · subst n
          rw [updated, selected, ← extension]
          apply TcpLayerTopTimersTickReads.current_key_extendMany
          rw [← length]
          exact TcpLayerTopRecoverable.subLog_take_length_le nm (toHostLog (l ++ [.clockTick t])) i
        · simp [csNext, Function.update_apply, named]
      refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive (evs := tags.map Tagged.ev)
        selected updated record rfl rfl rfl rfl
        (by change next.own = _; rw [← extension]; rfl) ?_ pathRows.1.handOffs_complete ?_ frame nextOk
      · intro rx more member
        rcases TcpLayerTopTimersTickReads.mem_entries member with before | fromRebuilt | ⟨_, _, _, impossible⟩
        · obtain ⟨tag, present, same⟩ := List.mem_map.mp before
          rcases tagged tag present with rfl | rfl | ⟨_, rfl⟩ <;> dsimp only [notice, reduction] at same <;> cases same
        · obtain ⟨tag, present, same⟩ := List.mem_map.mp fromRebuilt
          rcases tagged tag present with rfl | rfl | ⟨_, rfl⟩ <;> dsimp only [notice, reduction] at same <;> cases same
        · cases impossible
      · intro i donor x stamp y outside found closes paired
        rw [List.getElem?_append_right outside] at found
        obtain ⟨tag, present, same⟩ := List.mem_map.mp (List.mem_of_getElem? found)
        obtain ⟨_, rfl⟩ := HostEv.conn.inj same
        rcases tagged tag present with rfl | rfl | ⟨_, rfl⟩ <;> dsimp only [notice, reduction] at closes <;> cases closes
    · rw [shape]
      exact reductionKeepsReopens reported current init selected pathTrace
  have reductionTailProto (reported : U32) (current : Option CongestionVars) :
      (incAfterReductionTail reported current).proto =
        incPath.proto ++ [.pathMtuReduced t
          (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))] := by
    let room := flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
    change proj (entries (incAfterReductionTail reported current).log) = _
    rw [reductionTailEntries]
    change proj ((entries incPath.log ++ [.icmp t (tcpErroredOf e),
      .wire (.pathMtuReduced t room)]) ++ congestionTail current) = _
    rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopDataRfc.proj_append,
      show proj ([.icmp t (tcpErroredOf e), .wire (.pathMtuReduced t room)] :
        List (Entry Msg)) = [.pathMtuReduced t room] from rfl,
      neutralCongestionTail current,
      List.append_nil]
    rfl
  have reductionTailPathRoom (reported : U32) (current : Option CongestionVars)
      (written : PathMtuWrite row reduced reported.val
        (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row)) :
      ∀ event ∈ (incAfterReductionTail reported current).proto, ∀ time limit,
        (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
          fixedHeaderLen + 12 ≤ limit := by
    have floor := path_mtu_preserves_floor
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      mtu qtl qihl path (pathCong.path_floor hft)
    obtain ⟨pathMss, _, _, _, writtenMss, _, _, _, _, _, _, _, _, shape⟩ := written
    have readMss : reduced.send_cold.path_mss = pathMss := by rw [shape]
    rw [readMss, writtenMss] at floor
    let room := flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
    have enough : fixedHeaderLen + 12 ≤ room :=
      (show fixedHeaderLen + 12 ≤ minPathMtu4 - 20 by decide).trans (Nat.le_max_right _ _)
    intro event member time limit kind
    rw [reductionTailProto reported current, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact matchedPath.path_room event old time limit kind
    · rcases kind with equal | impossible
      · cases equal
        exact enough
      · cases impossible
  let reductionTailBatch (reported : U32) (current : Option CongestionVars) :
      List (CallsEv Msg) :=
    (reductionTailTags reported current).map
      (fun tag => .host (.conn (slotRecordId at_ row) tag))
  let reductionTailCalls (reported : U32) (current : Option CongestionVars) :
      List (CallsEv Msg) :=
    .clockTick t :: reductionTailBatch reported current
  have reductionTailCallsLog (reported : U32) (current : Option CongestionVars) :
      toHostLog (l ++ reductionTailCalls reported current) =
        toHostLog (l ++ [.clockTick t]) ++ (reductionTailTags reported current).map
          (HostEv.conn (slotRecordId at_ row)) := by
    unfold reductionTailCalls
    rw [← List.singleton_append, ← List.append_assoc, toHostLog_append]
    cases current <;> rfl
  have reductionTailCallsTime (reported : U32) (current : Option CongestionVars) :
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t (reductionTailCalls reported current) := by
    intro event member time read
    cases current <;>
      simp only [reductionTailCalls, reductionTailBatch, reductionTailTags, congestionTail,
        Option.toList_none, Option.toList_some, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at member
    · rcases member with rfl | rfl | rfl
      all_goals
        simp only [Rfc.time, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
          Ev.time, Entry.time, Option.some.injEq] at read
        exact read.symm
    · rcases member with rfl | rfl | rfl | rfl
      all_goals
        simp only [Rfc.time, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
          Ev.time, Entry.time, Option.some.injEq] at read
        exact read.symm
  have reducedRecordTail
      (cut : min reduced.send_cold.path_mss.val pathCap <
        min row.send_cold.path_mss.val pathCap) :
      ∃ (reported : U32) (current : Option CongestionVars) (init : List (Inc Msg)),
        cs (slotRecordId at_ row) = init ++ [incPath] ∧
        PathMtuWrite row reduced reported.val
          (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row) ∧
        let next := incAfterReductionTail reported current
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ reductionTailCalls reported current))
          (Function.update cs (slotRecordId at_ row) (init ++ [next])) (tcpCookieTags cookieKey) ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t (reductionTailCalls reported current) ∧
        next.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig pathOffer pathHanded ∧
        TcpLayerTopRowPath.RowPathCong deviceMtu row1 next ∧
        (∀ event ∈ next.proto, ∀ time limit,
          (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
            fixedHeaderLen + 12 ≤ limit) ∧
        NoPendingEndpointObligations tcpEndpointConfig next.agreed
          (entries next.log) next.start.isReopened (next.own.any Ev.isRebuilt) ∧
        congestionNow (entries next.log) = current ∧
        (established incPath.agreed incPath.proto = true ↔ current.isSome = true) ∧
        (∀ record, current = some record →
          record.cwnd = row1.congestion.cwnd.val ∧
          record.ssthresh = row1.congestion.ssthresh.val ∧
          record.smss = row1.congestion.mss.val) := by
    obtain ⟨reported, written, pathTrace, pathPending⟩ := reducingTrace cut
    obtain ⟨current, nextTrace, nextPending, observed, establishedTail, nativeRecord⟩ :
        ∃ current : Option CongestionVars,
          EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
            tcpEndpointConfig incPath.agreed
            (reductionLog reported ++ congestionTail current) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt) ∧
          NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
            (reductionLog reported ++ congestionTail current) incPath.start.isReopened (incPath.own.any Ev.isRebuilt) ∧
          congestionNow (reductionLog reported ++ congestionTail current) = current ∧
          (established incPath.agreed incPath.proto = true ↔ current.isSome = true) ∧
          (∀ record, current = some record →
            record.cwnd = row1.congestion.cwnd.val ∧
            record.ssthresh = row1.congestion.ssthresh.val ∧
            record.smss = row1.congestion.mss.val) := by
      by_cases connected : established incPath.agreed incPath.proto = true
      · obtain ⟨current, cwnd, ssthresh, smss, nextTrace, nextPending⟩ :=
          traceAfterReduction reported written connected pathTrace pathPending
        refine ⟨some current, nextTrace, nextPending, ?_, by simp [connected],
          ?_⟩
        · exact TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _
        · intro other eq
          obtain rfl := Option.some.inj eq
          exact ⟨cwnd, ssthresh, smss⟩
      · have noCongestion := path_reduction_no_congestion_before_established
          (t := t) (limit := flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
          (ie := tcpErroredOf e) trace connected
        refine ⟨none, ?_, ?_, ?_, by simp [connected], ?_⟩
        · simpa only [congestionTail, Option.toList_none, List.map_nil, List.append_nil] using pathTrace
        · simpa only [congestionTail, Option.toList_none, List.map_nil, List.append_nil] using pathPending
        · simpa only [congestionTail, Option.toList_none, List.map_nil, List.append_nil,
            reductionLog] using noCongestion
        · intro record impossible
          cases impossible
    obtain ⟨init, selected⟩ := List.getLast?_eq_some_iff.mp lastPath
    have nextOk : (incAfterReductionTail reported current).Ok
        (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig pathOffer pathHanded := by
      cases current with
      | none =>
        simpa only [incAfterReductionTail, congestionTail, Option.toList_none,
          List.map_nil, List.append_nil] using incAfterReductionOk reported pathTrace
      | some current =>
        apply TcpLayerTopDataHostBurst.inc_ok_snoc_entry
          (incAfterReductionOk reported pathTrace)
        · intro _ _
          trivial
        · intro nextNet read
          have same := Option.some.inj (read.symm.trans networkRead)
          subst nextNet
          change EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
            tcpEndpointConfig incPath.agreed
            (entries (incAfterReduction reported).log ++ [.congestion t current])
            incPath.start.isReopened pathOffer pathHanded _
          rw [incAfterReductionEntries]
          exact_flag nextTrace
    refine ⟨reported, current, init, selected, written, ?_,
      reductionTailCallsTime reported current, nextOk, ?_,
      reductionTailPathRoom reported current written, ?_, ?_, establishedTail,
      nativeRecord⟩
    · rw [reductionTailCallsLog]
      exact reductionHostReads reported current init selected pathTrace nextOk
    · apply pathRowAfterReduction reported written _ (congestionTail current)
        (reductionTailEntries reported current)
      intro entry member time limit
      cases current with
      | none => simp [congestionTail] at member
      | some vars =>
        have eq : entry = .congestion t vars := by
          simpa only [congestionTail, Option.toList_some, List.map_cons,
            List.map_nil, List.mem_singleton] using member
        subst entry
        constructor <;> intro incompatible <;> cases incompatible
    · change NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
        (entries (incAfterReductionTail reported current).log) incPath.start.isReopened
          ((incAfterReductionTail reported current).own.any Ev.isRebuilt)
      rw [reductionTailEntries]
      exact_flag (nextPending)
    · rw [reductionTailEntries]
      exact observed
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
        ?_⟩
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
      cutMssLe, cutCwndLe, cutFloor, cutOneSegment, storedWf, rowShape⟩ := finalRowShape
    have unchangedParts (part : TcpLayerTopFrame.Part)
        (kept : part ∉ [TcpLayerTopFrame.Part.agreed, .congestion]) :
        part.Same row row1 := by
      rw [rowShape]
      cases part
      case agreed => exact (kept (by simp)).elim
      case congestion => exact (kept (by simp)).elim
      case now => exact Nat.le_refl _
      case offerTs => rfl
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
    have postClock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu final
        (l ++ reductionTailCalls reported current) := by
      refine hRel.clock_inv.frame [.log, .clock, .rows] ?_ ?_
      · clock_same
        case clockLe => rw [clockRead, heff]; exact Nat.le_max_left _ _
        case count => rw [step.count, clockRows]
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
              (by rw [rowShape]) step.clk_le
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
      simp only [reductionLog, suffix, pathEvent, List.append_assoc,
        List.cons_append, List.nil_append]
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
      · refine ⟨sndRead, ?_, ?_, ?_⟩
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
      · have stepRto (log : List (Entry Msg)) :
            rtoAfter tcpEndpointConfig.rto incPath.agreed (log ++ [.wire pathEvent]) =
              rtoAfter tcpEndpointConfig.rto incPath.agreed log := by
          have same : established incPath.agreed (proj (log ++ [.wire pathEvent])) =
              established incPath.agreed (proj log) := by
            rw [TcpLayerTopDataRfc.proj_append]
            change established incPath.agreed (proj log ++ [pathEvent]) = _
            unfold established
            rw [TcpProtoSpec.Progress.peerSyn_quiet pathQuiet,
              TcpProtoSpec.Progress.sndState_quiet pathQuiet]
          unfold rtoAfter
          rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
          dsimp only [rtoStep, pathEvent]
          rw [same, Bool.and_assoc, Bool.and_not_self, Bool.and_false]
          simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, fun y => ?_⟩
        · rw [entriesSnoc]
          have neutral (log : List (Entry Msg)) :
              rtoAfter tcpEndpointConfig.rto incPath.agreed (log ++ congestionTail current) =
                rtoAfter tcpEndpointConfig.rto incPath.agreed log := by
            cases current with
            | none => simp [congestionTail]
            | some record =>
              exact TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ _ rfl
                (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
          rw [neutral, stepRto]
          exact TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ _ rfl
            (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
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
      · intro latched
        show probeLatched next.agreed next.proto = true
        rw [protocolRead, probeLatched_snoc_of _ _ _ (fun _ h => by simp only [pathEvent] at h; cases h)
          (fun _ h => by simp only [pathEvent] at h; cases h) (fun _ _ h => by simp only [pathEvent] at h; cases h)]
        exact latched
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
        (by rw [rowShape]) (by rw [rowShape]) entriesRead agreementRead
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
    have rowChecks :=
      path_reduction_row_checks step pathRows.1 rowShape hft selectedLive
        nextSyns congestionWellFormed storedWf postMatch
    have postRows : RowsInv mem laws config key cookieKey deviceMtu final csNext
        (l ++ reductionTailCalls reported current) := by
      rw [logSplit]
      exact TcpLayerTopFrameHostRows.rowsInv_after step pathReads pathRows.1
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
      refine ⟨⟨csNext, nextReads⟩,
        by rw [owedLog]; exact hRel.kept.allowed.2.1,
        by rw [reportLog]; exact hRel.kept.allowed.2.2.1,
        postClock.non_decreasing,
        unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1
          (by cases current <;> simp [reductionTailCalls, reductionTailBatch,
            reductionTailTags, congestionTail]),
        hostChallengeThrottleOk_without_host_limit rfl,
      pathLimitOk_append hRel.kept.allowed.2.2.2.2.2.2
        (by cases current <;> simp [reductionTailCalls, reductionTailBatch,
            reductionTailTags, congestionTail, CallsEv.sizeQuiet])⟩
    have oldActive := TcpLayerTopFrameHost.active_before step selectedLive
    have beforeChecks :=
      path_reduction_not_before_checks step pathNotBefore oldActive livePath rowShape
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
        rowShape keepsOwes repliesRead sndRead dueAck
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
          no_wire_close := ?_
          no_rtt_cleared := ?_
          open_first := ?_ }
      · rw [reductionTailCallsLog]
        exact clockedRel.no_wire_close.append
          (path_reduction_keeps_lifecycle (tcpErroredOf e) (slotRecordId at_ row) t
            (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
            incPath.pair current).1
      · rw [reductionTailCallsLog]
        exact clockedRel.no_rtt_cleared.append
          (path_reduction_no_rtt_cleared (tcpErroredOf e) (slotRecordId at_ row) t
            (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
            incPath.pair current)
      · rw [reductionTailCallsLog]
        exact clockedRel.open_first.append
          (path_reduction_keeps_lifecycle (tcpErroredOf e) (slotRecordId at_ row) t
            (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
            incPath.pair current).2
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
        hf_i.max_lt_limit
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
          (tailRecords current establishedTail.mpr ((hold at_ row hslot).last incPath lastPath))
          retainedDeadline retainedRetry⟩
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
