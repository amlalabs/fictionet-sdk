import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Next
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Host.IncOk
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Trace.Step
import TcpLayer.Lemmas.Row.Path.SizeRefusal.PathCong
import TcpLayer.Lemmas.Row.Path.SizeRefusal.CutFacts
import TcpLayer.Lemmas.Row.Path.Native.CapAfterWrite
import TcpLayer.Lemmas.Timers.Tick.RecordInputs

/-! # The connection's record after a lowering size refusal

IP's refusal `.sizeRefusal t L` is an input no rule asks anything of, and the
reduction `.pathMtuReduced t L` after it is a valid step of the connection's
log (RFC 1191 section 6.4: the limit lowers the path limit), and, in a
synchronized state, the congestion record of the SMSS the cut leaves follows
it (`CongestionRecordOk`). `size_record_step` gives the record after both:
the host readings, the pending obligations, the congestion record in force,
the path room, and the row's path facts against it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowPath
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopDataOnTime (extendOwn)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- The written SMSS fits the SMSS cap of the log with the reduction, on a
synchronized row of a route-free log, when the limit lowers the log's path
limit: the old SMSS is within the send MSS less the options
(`RowMatchesInc.cong_sync`), and the limit less the headers is within the
path limit before it and is the path limit after it. -/
theorem size_cut_smssCap {l : List (CallsEv Msg)} {nm : Nat} {row w : conn.Conn B E}
    {inc : Inc Msg} {cap : Nat}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (routes : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (four : HasFourTuple row.state)
    (establishedRow : established inc.agreed inc.proto = true)
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (networkRead : network inc.pair = some net)
    (write : SegmentLimitWrite row w cap (match row.agreed.stamps with | .Off => 0 | .On => 12))
    (lowers : cap < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto)
    (t : Nat) :
    w.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed
      ((entries inc.log ++ [.sizeRefusal t cap]) ++ [.wire (.pathMtuReduced t cap)]) := by
  have notSynSent := TcpLayerTopTimersTickRecordInputs.not_synSent_of_established
    matched establishedRow
  have hts := TcpLayerTopRowPathNative.ts_le_options matched four notSynSent
  obtain ⟨-, -, hcap, -⟩ := matched.cong_sync four establishedRow
  have hroute0 : routeOptionFloor net (entries inc.log) = 0 := by
    simp [routeOptionFloor, routes.1, routes.2]
  have hpeer : (peerSyn (proj (entries inc.log))).isSome = true := by
    unfold established at establishedRow
    exact (Bool.and_eq_true _ _ ▸ establishedRow).1
  have hsend : sendMssNow net.version inc.agreed (proj (entries inc.log)) = inc.agreed.sendMss := by
    unfold sendMssNow; simp [hpeer]
  have hver : net.version = rowIpVersion row := by
    rw [← matched.pair_eq four] at networkRead
    unfold endsToPair at networkRead
    cases kind : row.ends.network <;>
      simp only [kind, network, Option.some.injEq] at networkRead <;>
      subst net <;> simp [rowIpVersion, kind, Network.version]
  rw [smssCap_append_size_reduction, routeOptionFloor_snoc_input, hroute0,
    write.congestion_mss_val]
  unfold smssCap effSndMss
  rw [proj_snoc_input, routeOptionFloor_snoc_input, hsend, hroute0, hver]
  change _ ≤ min (min (inc.agreed.sendMss + 20) (cfgPath deviceMtu rb key (rowIpVersion row) inc.proto) - _ - 0) _
  unfold rowOptions at hts
  generalize (if tsOkNow inc.agreed (proj (entries inc.log)) then 12 else 0) = ts at hts ⊢
  generalize cfgPath deviceMtu rb key (rowIpVersion row) inc.proto = L at lowers ⊢
  unfold fixedHeaderLen
  cases stamps : row.agreed.stamps <;> simp only [stamps] at hcap hts ⊢ <;>
    simp only [Nat.min_def] at hcap ⊢ <;> split_ifs at hcap ⊢ <;> omega

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

/-- The record step of a size refusal whose limit lowers the path limit of the log. -/
theorem size_record_step_of {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {row w : conn.Conn B E} {init : List (Inc Msg)} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (hR : HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs cookies)
    (named : nm ∈ names (toHostLog l))
    (selected : cs nm = init ++ [inc])
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (pathCong : RowPathCong deviceMtu row inc)
    (four : HasFourTuple row.state)
    (routes : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (t : Nat) (logTime : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (timeWaitLive : timeWait inc.agreed inc.proto = true → t < twAnchor inc.agreed inc.proto + 2 * mslMs)
    (cap : Nat)
    (write : SegmentLimitWrite row w cap (match row.agreed.stamps with | .Off => 0 | .On => 12))
    (lowers : fixedHeaderLen + minSendMss ≤ cap ∧ cap < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto) :
    ∃ current : Option CongestionVars,
      let next := sizeNext inc t cap current
      HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l ++ (sizeReductionHostTags inc.pair t cap current).map (HostEv.conn nm))
        (Function.update cs nm (init ++ [next])) cookies ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries next.log)
        inc.start.isReopened (next.own.any Ev.isRebuilt) ∧
      congestionNow (entries next.log) = current ∧
      (established inc.agreed inc.proto = true ↔ current.isSome = true) ∧
      (∀ record, current = some record →
        record.cwnd = w.congestion.cwnd.val ∧
        record.ssthresh = w.congestion.ssthresh.val ∧
        record.smss = w.congestion.mss.val) ∧
      (∀ event ∈ next.proto, ∀ time limit,
        (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
          fixedHeaderLen + 12 ≤ limit) := by
  have recorded : inc ∈ cs nm := by rw [selected]; simp
  have record := hR.1 nm named
  obtain ⟨net, networkRead, eventOk, trace⟩ := record.2.2.2.2.2.2.2.2 inc recorded
  have versionRead : net.version = rowIpVersion row := by
    rw [← matched.pair_eq four] at networkRead
    unfold endsToPair at networkRead
    cases kind : row.ends.network <;>
      simp only [kind, network, Option.some.injEq] at networkRead <;>
      subst net <;> simp [rowIpVersion, kind, Network.version]
  have valid := trace.2.2.2.2.1
  have openingLimit : cfgPath deviceMtu rb key (rowIpVersion row) inc.proto ≤
      cfgPath deviceMtu rb key (rowIpVersion row) [] := by
    have sync := pathCong.path_sync four rb key
    have clamped := Nat.min_le_right row.send_cold.path_mss.val
      (cfgPath deviceMtu rb key (rowIpVersion row) [] - fixedHeaderLen)
    rw [sync] at clamped
    have below := lowers.2
    have opening : 20 ≤ cfgPath deviceMtu rb key (rowIpVersion row) [] := by
      rw [cfgPath_nil]; exact tcpDeviceMms_ge _ _
    unfold fixedHeaderLen at clamped
    omega
  have maxLimit := valid.2.2.2.2.2.1
  change cfgPath deviceMtu rb key net.version [] ≤ maxSegmentLen net at maxLimit
  rw [versionRead] at maxLimit
  have limitBound : cap ≤ maxSegmentLen net := by have := lowers.2; omega
  -- the protocol state the reduction is taken in
  have lastAckLive : lastAck inc.agreed inc.proto = true →
      ourFinAcked inc.agreed inc.proto = false := by
    intro last
    have lastRead := (matched.state_sync four).2.2.1
    have ackRead := (matched.state_sync four).2.2.2
    rw [last] at lastRead
    cases state : row.state <;> simp only [state] at lastRead ackRead
    all_goals first | exact ackRead | cases lastRead
  have eventNext : EventOk net (tcpLocalConfigOf rb deviceMtu key) inc.agreed
      (proj (entries inc.log), .pathMtuReduced t cap) :=
    pathMtuReduced_eventOk net (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto t cap
      (TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed valid)
      matched.not_ended matched.not_awaiting_rst matched.not_pending_abort lastAckLive
      timeWaitLive
      ⟨by
        have floor := lowers.1
        have floorVal : fixedHeaderLen + minSendMss = 68 := rfl
        unfold fixedHeaderLen at floorVal ⊢
        omega, limitBound⟩
  have traceTime : ∀ entry ∈ entries inc.log, entry.time ≤ t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR logTime named inc recorded
  -- IP's refusal, then the reduction
  let refusedLog : List (Entry Msg) := entries inc.log ++ [.sizeRefusal t cap]
  obtain ⟨refusedTrace, -⟩ := endpointTraceUntimed_and_noPending_snoc_size_input
    (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed (entries inc.log)
    inc.start.isReopened t cap trace matched.no_pending_obl traceTime
  obtain ⟨reducedTrace, reducedPending⟩ := endpointTrace_snoc_size_reduction
    (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed (entries inc.log)
    inc.start.isReopened t cap trace matched.no_pending_obl traceTime eventNext
  have refusedTime : ∀ entry ∈ refusedLog, entry.time ≤ t := by
    intro entry member
    rcases List.mem_append.mp member with old | new
    · exact traceTime entry old
    · rw [List.mem_singleton] at new
      subst new
      exact Nat.le_refl _
  -- the congestion record in force after the cut
  obtain ⟨current, nextTrace, nextPending, observed, establishedTail, nativeRecord⟩ :
      ∃ current : Option CongestionVars,
        EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
          (refusedLog ++ .wire (.pathMtuReduced t cap) :: sizeCongestionTail t current)
          inc.start.isReopened (hostStaleOffer (toHostLog l) cs nm inc)
          (hostHandedOff (toHostLog l) cs nm inc) (inc.own.any Ev.isRebuilt) ∧
        NoPendingEndpointObligations tcpEndpointConfig inc.agreed
          (refusedLog ++ .wire (.pathMtuReduced t cap) :: sizeCongestionTail t current)
          inc.start.isReopened (inc.own.any Ev.isRebuilt) ∧
        congestionNow (refusedLog ++ .wire (.pathMtuReduced t cap) ::
          sizeCongestionTail t current) = current ∧
        (established inc.agreed inc.proto = true ↔ current.isSome = true) ∧
        (∀ record, current = some record →
          record.cwnd = w.congestion.cwnd.val ∧
          record.ssthresh = w.congestion.ssthresh.val ∧
          record.smss = w.congestion.mss.val) := by
    have split (c : Option CongestionVars) :
        refusedLog ++ .wire (.pathMtuReduced t cap) :: sizeCongestionTail t c =
          (refusedLog ++ [.wire (.pathMtuReduced t cap)]) ++ sizeCongestionTail t c := by
      simp
    by_cases connected : established inc.agreed inc.proto = true
    · obtain ⟨⟨previous, seen₀, oldWindow, oldThreshold, oldMss⟩, _⟩ :=
        matched.cong_sync four connected
      have seen : congestionNow refusedLog = some previous := by
        change congestionNow (entries inc.log ++ [.sizeRefusal t cap]) = _
        rw [congestionNow_snoc_input]
        exact seen₀
      obtain ⟨_, _, cmss, _, _, _, cmssRead, _, cmssLe, _, _, _, window, shape⟩ := id write
      have nativeMss : w.congestion.mss = cmss := by rw [shape]
      have nativeThreshold : w.congestion.ssthresh = row.congestion.ssthresh := by rw [shape]
      let vars : CongestionVars :=
        { previous with
          cwnd := w.congestion.cwnd.val,
          ssthresh := w.congestion.ssthresh.val,
          smss := w.congestion.mss.val }
      have capOk := size_cut_smssCap matched routes four connected rb key net
        networkRead write lowers.2 t
      have windowLe : vars.cwnd ≤ previous.cwnd := by
        rw [oldWindow]
        exact window.cwnd_le
      have recordOk := congestion_record_after_size_reduction (tcpLocalConfigOf rb deviceMtu key) net
        inc.agreed refusedLog t cap previous vars seen windowLe
        (by simp only [vars, nativeThreshold, oldThreshold]; exact Nat.le_refl _)
        capOk
        (by simp only [vars, nativeMss, oldMss]; exact cmssLe)
      obtain ⟨tr, pend⟩ := size_reduction_congestion_trace (tcpLocalConfigOf rb deviceMtu) key net 0
        tcpEndpointConfig inc.agreed refusedLog inc.start.isReopened t cap previous vars
        seen windowLe refusedTime recordOk reducedTrace reducedPending
      refine ⟨some vars, ?_, ?_, ?_, by simp [connected], ?_⟩
      · rw [split]; exact tr
      · rw [split]; exact pend
      · rw [split]
        exact TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _
      · intro other eq
        obtain rfl := Option.some.inj eq
        exact ⟨rfl, rfl, rfl⟩
    · have noCongestion := size_reduction_no_congestion_before_established
        (t := t) (limit := cap) refusedTrace (by
          rw [proj_snoc_input]
          exact connected)
      refine ⟨none, ?_, ?_, ?_, by simp [connected], ?_⟩
      · simpa [refusedLog, sizeCongestionTail] using reducedTrace
      · simpa [refusedLog, sizeCongestionTail] using reducedPending
      · simpa [refusedLog, sizeCongestionTail] using noCongestion
      · intro _ impossible
        cases impossible
  refine ⟨current, ?_, ?_, ?_, establishedTail, nativeRecord, ?_⟩
  · -- the host readings
    have nextOk := size_reduction_inc_ok inc t cap current ⟨net, networkRead, eventOk, trace⟩
      (fun other read => by
        obtain rfl := Option.some.inj (read.symm.trans networkRead)
        exact refusedTrace)
      (fun other read => by
        obtain rfl := Option.some.inj (read.symm.trans networkRead)
        exact reducedTrace)
      (fun other read => by
        obtain rfl := Option.some.inj (read.symm.trans networkRead)
        exact nextTrace)
    have reopens := record.2.2.2.1
    have linked := record.2.1
    have pairs := record.2.2.1
    rw [selected] at reopens linked pairs
    have nextReopens := size_reduction_reopens (pre := init) (c := inc) t cap current reopens
      linked pairs (fun other read => by
        obtain rfl := Option.some.inj (read.symm.trans networkRead)
        have v := reducedTrace.2.2.2.2.1
        rwa [proj_snoc_size, proj_snoc_input] at v)
    exact size_reduction_host_reads hR named selected t cap current logTime matched.not_ended
      complete nextOk nextReopens
  · have rebuilt := sizeNext_rebuilt inc t cap current
    rw [rebuilt, sizeNext_entries]
    simpa [refusedLog, sizeSuffix, sizeTagEntries] using nextPending
  · rw [sizeNext_entries]
    simpa [refusedLog, sizeSuffix, sizeTagEntries] using observed
  · intro event member time limit kind
    rw [sizeNext_proto, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact matched.path_room event old time limit kind
    · rcases kind with equal | impossible
      · cases equal
        have floor := lowers.1
        have floorVal : fixedHeaderLen + minSendMss = 68 := rfl
        unfold fixedHeaderLen at floorVal ⊢
        omega
      · cases impossible

/-- The record step of a lowering size refusal. -/
theorem size_record_step {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {row w : conn.Conn B E} {init : List (Inc Msg)} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (hR : HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs cookies)
    (named : nm ∈ names (toHostLog l))
    (selected : cs nm = init ++ [inc])
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (pathCong : RowPathCong deviceMtu row inc)
    (four : HasFourTuple row.state)
    (range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535))
    (routes : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (t : Nat) (logTime : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (timeWaitLive : timeWait inc.agreed inc.proto = true → t < twAnchor inc.agreed inc.proto + 2 * mslMs)
    (cap : Nat) (atLeast : 48 ≤ cap - 20)
    (write : SegmentLimitWrite row w cap (match row.agreed.stamps with | .Off => 0 | .On => 12))
    (lowered : w.agreed.send_mss.val < row.agreed.send_mss.val) :
    (fixedHeaderLen + minSendMss ≤ cap ∧ cap < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto) ∧
    ∃ current : Option CongestionVars,
      let next := sizeNext inc t cap current
      HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l ++ (sizeReductionHostTags inc.pair t cap current).map (HostEv.conn nm))
        (Function.update cs nm (init ++ [next])) cookies ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries next.log)
        inc.start.isReopened (next.own.any Ev.isRebuilt) ∧
      congestionNow (entries next.log) = current ∧
      (established inc.agreed inc.proto = true ↔ current.isSome = true) ∧
      (∀ record, current = some record →
        record.cwnd = w.congestion.cwnd.val ∧
        record.ssthresh = w.congestion.ssthresh.val ∧
        record.smss = w.congestion.mss.val) ∧
      (∀ event ∈ next.proto, ∀ time limit,
        (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
          fixedHeaderLen + 12 ≤ limit) := by
  have options : (match row.agreed.stamps with | .Off => 0 | .On => 12) = rowOptions row := by
    unfold rowOptions
    cases row.agreed.stamps <;> rfl
  have sendLowered : cap - 20 - rowOptions row < row.agreed.send_mss.val := by
    have smss := write.send_mss_val
    rw [options] at smss
    rw [smss] at lowered
    omega
  have lowers := TcpLayerSizeRefusal.lowers_of_send_lowered matched pathCong four range rb key cap
    atLeast sendLowered
  exact ⟨lowers, size_record_step_of rb key hR named selected matched pathCong four routes complete
    t logTime timeWaitLive cap write lowers⟩

end TcpLayerSizeRefusal
