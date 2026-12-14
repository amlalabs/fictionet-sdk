import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Next
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Host.IncOk
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Trace.Step
import TcpLayer.Lemmas.Row.Path.SizeRefusal.PathCong
import TcpLayer.Lemmas.Timers.Tick.RecordInputs

/-! # The connection's record after IP's refusal and the reduction alone

A size refusal taken as a lost segment logs IP's refusal `.sizeRefusal t L`
and the reduction `.pathMtuReduced t L` (RFC 1191 section 6.4, RFC 8201
section 5.4) before the segment goes as sent, and any congestion record after
that. `size_record_step_bare` gives the record after the first two entries
alone (`sizeNext inc t L none`): the host readings, the pending obligations,
no congestion state before the connection is synchronized, and the path room. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowPath
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

/-- The record step of IP's refusal and the reduction, with no record after them. -/
theorem size_record_step_bare {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {row : conn.Conn B E} {init : List (Inc Msg)} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (hR : HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs cookies)
    (named : nm ∈ names (toHostLog l))
    (selected : cs nm = init ++ [inc])
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (pathCong : RowPathCong deviceMtu row inc)
    (four : HasFourTuple row.state)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (t : Nat) (logTime : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (timeWaitLive : timeWait inc.agreed inc.proto = true → t < twAnchor inc.agreed inc.proto + 2 * mslMs)
    (cap : Nat)
    (lowers : fixedHeaderLen + minSendMss ≤ cap ∧ cap < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto) :
    let next := sizeNext inc t cap none
    HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l ++ (sizeReductionHostTags inc.pair t cap none).map (HostEv.conn nm))
      (Function.update cs nm (init ++ [next])) cookies ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries next.log)
      inc.start.isReopened (next.own.any Ev.isRebuilt) ∧
    (established inc.agreed inc.proto ≠ true → congestionNow (entries next.log) = none) ∧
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
      rw [cfgPath_nil]; cases rowIpVersion row <;> decide
    unfold fixedHeaderLen at clamped
    omega
  have maxLimit := valid.2.2.2.2.2.1
  change cfgPath deviceMtu rb key net.version [] ≤ maxSegmentLen net at maxLimit
  rw [versionRead] at maxLimit
  have limitBound : cap ≤ maxSegmentLen net := by have := lowers.2; omega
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
  obtain ⟨refusedTrace, -⟩ := endpointTraceUntimed_and_noPending_snoc_size_input
    (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed (entries inc.log)
    inc.start.isReopened t cap trace matched.no_pending_obl traceTime
  obtain ⟨reducedTrace, reducedPending⟩ := endpointTrace_snoc_size_reduction
    (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed (entries inc.log)
    inc.start.isReopened t cap trace matched.no_pending_obl traceTime eventNext
  have nextEntries : entries (sizeNext inc t cap none).log =
      (entries inc.log ++ [.sizeRefusal t cap]) ++ [.wire (.pathMtuReduced t cap)] := by
    rw [sizeNext_entries_snoc]
    simp [sizeCongestionTail]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the host readings
    have nextOk := size_reduction_inc_ok inc t cap none ⟨net, networkRead, eventOk, trace⟩
      (fun other read => by
        obtain rfl := Option.some.inj (read.symm.trans networkRead)
        exact refusedTrace)
      (fun other read => by
        obtain rfl := Option.some.inj (read.symm.trans networkRead)
        exact reducedTrace)
      (fun other read => by
        obtain rfl := Option.some.inj (read.symm.trans networkRead)
        exact reducedTrace)
    have reopens := record.2.2.2.1
    have linked := record.2.1
    have pairs := record.2.2.1
    rw [selected] at reopens linked pairs
    have nextReopens := size_reduction_reopens (pre := init) (c := inc) t cap none reopens
      linked pairs (fun other read => by
        obtain rfl := Option.some.inj (read.symm.trans networkRead)
        have v := reducedTrace.2.2.2.2.1
        rwa [proj_snoc_size, proj_snoc_input] at v)
    exact size_reduction_host_reads hR named selected t cap none logTime matched.not_ended
      complete nextOk nextReopens
  · rw [sizeNext_rebuilt, nextEntries]
    exact reducedPending
  · intro notEstablished
    rw [nextEntries]
    exact size_reduction_no_congestion_before_established refusedTrace (by
      rw [proj_snoc_input]
      exact notEstablished)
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

end TcpLayerSizeRefusal
