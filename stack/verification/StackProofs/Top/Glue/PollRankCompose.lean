import StackProofs.Top.Glue.PollRankComposeCore
import StackProofs.Top.Glue.PollRankLowerReady
import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollRankUdp

/-! Concrete discharge of `PollEgressRank`, `EgressCalls`, `egress_loop`, and
public `InterfaceOf.poll` progress by composing the lower-drain, TCP, and UDP
same-clock rank theorems. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open TcpLayerTopInv TcpProtoSpec.HostForm
open UdpQueue UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- Concrete same-clock transport egress work over the typed `SocketSet`,
combining TCP's `(retryBurst, tailHead)` work and UDP's `(burst, errs, free)`
work at fixed clock `tick` and UDP row count `udpRows`. -/
noncomputable def pollTransportWork
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (udpRows : Usize) (tick : U64)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Nat :=
  splitTransportWork
    (tcpEgressWork tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst udpRows tick)
    ss

/-- Concrete `TransportRankSpec` combining `PollRankTcp`, `PollRankUdp`,
`PollRankUdpPull`, and `PollRankLower.lower_step_keeps_last_now`. -/
theorem transportRankSpec_concrete
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (tick : U64) (hTick : tick.val < U64.max)
    {tcpLaws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {tcpCookieKey : Option TcpCookieKey} {deviceMtu : U32}
    (hUdpEntries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hUdpMeta : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUdpRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {udpCfg : Cfg} {udpRows : Usize} {udpFacts : Udp.Host.Facts}
    (hSendFacts : udpFacts.sendFacts = sendFactsOf udpCfg) :
    TransportRankSpec R MB driver now tcp udp isIp tick
      (TcpLive tcp.fictionet_layer_tcpmemoryMemoryInst tcpLaws tcpCfg tcpKey tcpCookieKey deviceMtu)
      (UdpLive udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpRows)
      (tcpEgressWork tcp.fictionet_layer_tcpmemoryMemoryInst)
      (udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst udpRows tick) where
  tcpTurn := by
    intro s s' dev dev' set set' udpMay changed changed' went hTcp hClk ran
    obtain ⟨hLive, hLe, hLt, hUdp, hNow⟩ :=
      tcp_turn_egressWork isIp driver tcp udp hTcp ran
    exact ⟨hLive, hLe, hLt, hUdp, hNow.trans hClk⟩
  udpTurn := by
    intro s s' dev dev' set set' tcpDue changed changed' went hUdp hClk ran
    obtain ⟨hLive, hLe, hLt, hTcp, hNow⟩ :=
      udp_turn_egressWork isIp driver tcp udp hUdpMeta hUdpRows hSendFacts hUdp (hClk ▸ hTick) ran
    rw [hClk] at hLe hLt
    exact ⟨hLive, hLe, hLt, hTcp, hNow.trans hClk⟩
  udpPullAll := by
    intro us us' hUdp _ pulled
    obtain ⟨_, hLive, hLe⟩ :=
      udp_pull_all_egressWork_le udp hUdpEntries hUdpMeta hUdpRows hSendFacts hUdp pulled
    exact ⟨hLive, hLe⟩
  lowerStepClock := by
    intro stack stack' dev dev' went step
    exact (lower_step_keeps_last_now driver now step).1
  tcpQuiet := by
    intro s s' dev dev' set set' udpMay changed changed' live ran
    exact tcp_turn_nothing_keeps_stack live ran
  udpQuiet := by
    intro s s' dev dev' set set' tcpDue changed changed' live clock ran
    have quiet := udp_turn_nothing_keeps_stack hUdpMeta hUdpRows hSendFacts live (clock ▸ hTick) ran
    rwa [clock] at quiet

/-- Concrete discharge of `PollEgressRank` from `EgressCalls`, reachable TCP/UDP
layer invariants, fixed egress clock `tick < U64.max`, and storage laws. -/
theorem poll_egress_rank_concrete
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) (tick : U64) (hTick : tick.val < U64.max)
    {tcpLaws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {tcpCookieKey : Option TcpCookieKey} {deviceMtu : U32}
    (hUdpEntries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hUdpMeta : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUdpRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {udpCfg : Cfg} {udpRows : Usize} {udpFacts : Udp.Host.Facts}
    (hSendFacts : udpFacts.sendFacts = sendFactsOf udpCfg)
    {live : State → Prop}
    (calls : EgressCalls driver now tcp udp isIp udpEmpty tcpIdle live)
    (liveClock : ∀ s, live s → s.ifaceState.stack.last_now = tick)
    (retransPos : ∀ s, live s → 0 < s.ifaceState.stack.link.nd.retrans_ms.val)
    (liveTcp : ∀ s, live s →
      TcpLive tcp.fictionet_layer_tcpmemoryMemoryInst tcpLaws tcpCfg tcpKey tcpCookieKey deviceMtu
        s.sockets.tcp.host)
    (liveUdp : ∀ s, live s →
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpRows s.sockets.udp.udp) :
    PollEgressRank driver now tcp udp isIp udpEmpty tcpIdle live :=
  poll_egress_rank_of_split calls liveClock liveTcp liveUdp
    (fun start _ _ _ _ alive drain owes => lower_drain_owes_burst_lt (retransPos start alive) drain owes)
    (transportRankSpec_concrete driver now tcp udp isIp tick hTick
      hUdpEntries hUdpMeta hUdpRows hSendFacts)

private theorem first_waiting_loop_total
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (s : sockets.udp.UdpSockets UM UE U P Rows Addr) (rows : Usize) :
    ∀ (fuel : Nat) (atIdx : Usize), rows.val - atIdx.val = fuel →
      ∃ out, sockets.udp.UdpSockets.first_waiting_loop udp s rows atIdx = ok out := by
  intro fuel
  induction fuel with
  | zero =>
    intro atIdx hfuel
    have hge : ¬ (atIdx < rows) := by scalar_tac
    exact ⟨core.num.Usize.MAX, by rw [sockets.udp.UdpSockets.first_waiting_loop.eq_def, ite_eq_right hge]⟩
  | succ fuel ih =>
    intro atIdx hfuel
    have hlt : atIdx < rows := by scalar_tac
    obtain ⟨o, _, hAt⟩ := hRows.law.agree s.udp.rows atIdx
    have hrow := hAt.row
    cases o with
    | none =>
      have htx : sockets.udp.UdpSockets.tx_len udp s atIdx = ok 0#usize := by
        unfold sockets.udp.UdpSockets.tx_len; rw [hrow, Std.bind_ok]
      have hnotGt : ¬ (0#usize > 0#usize) := by decide
      obtain ⟨next, hadd, hnext⟩ := Library.ok_of_spec
        (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
      have h1 : (1#usize : Usize).val = 1 := rfl
      obtain ⟨out, htail⟩ := ih next (by omega)
      refine ⟨out, ?_⟩
      rw [sockets.udp.UdpSockets.first_waiting_loop.eq_def, ite_eq_left hlt]
      simp only [htx, Std.bind_ok, hnotGt, ↓reduceIte, hadd, htail]
    | some sock =>
      have htx : sockets.udp.UdpSockets.tx_len udp s atIdx = ok sock.tx.len := by
        unfold sockets.udp.UdpSockets.tx_len; rw [hrow, Std.bind_ok]
      by_cases hgt : sock.tx.len > 0#usize
      · refine ⟨atIdx, ?_⟩
        rw [sockets.udp.UdpSockets.first_waiting_loop.eq_def, ite_eq_left hlt]
        simp only [htx, Std.bind_ok, hgt, ↓reduceIte]
      · obtain ⟨next, hadd, hnext⟩ := Library.ok_of_spec
          (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
        have h1 : (1#usize : Usize).val = 1 := rfl
        obtain ⟨out, htail⟩ := ih next (by omega)
        refine ⟨out, ?_⟩
        rw [sockets.udp.UdpSockets.first_waiting_loop.eq_def, ite_eq_left hlt]
        simp only [htx, Std.bind_ok, hgt, ↓reduceIte, hadd, htail]

private theorem udp_waiting_total_of_sim
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize}
    (s : sockets.udp.UdpSockets UM UE U P Rows Addr)
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n s.udp) :
    ∃ b, sockets.udp.UdpSockets.waiting udp s = ok b := by
  obtain ⟨_, _, sim⟩ := live
  by_cases hcnt : s.count = 0#usize
  · exact ⟨false, by unfold sockets.udp.UdpSockets.waiting; rw [ite_eq_left hcnt]⟩
  · by_cases hone : n = 1#usize
    · obtain ⟨o, _, hAt⟩ := hRows.law.agree s.udp.rows 0#usize
      have hrow := hAt.row
      cases o with
      | none =>
        have htx : sockets.udp.UdpSockets.tx_len udp s 0#usize = ok 0#usize := by
          unfold sockets.udp.UdpSockets.tx_len; rw [hrow, Std.bind_ok]
        refine ⟨false, ?_⟩
        unfold sockets.udp.UdpSockets.waiting sockets.udp.UdpSockets.rows
        simp only [hcnt, ↓reduceIte, sim.count, Std.bind_ok, hone, htx]
        rfl
      | some sock =>
        have htx : sockets.udp.UdpSockets.tx_len udp s 0#usize = ok sock.tx.len := by
          unfold sockets.udp.UdpSockets.tx_len; rw [hrow, Std.bind_ok]
        refine ⟨decide (sock.tx.len > 0#usize), ?_⟩
        unfold sockets.udp.UdpSockets.waiting sockets.udp.UdpSockets.rows
        simp only [hcnt, ↓reduceIte, sim.count, Std.bind_ok, hone, htx]
    · obtain ⟨out, hloop⟩ := first_waiting_loop_total udp hRows s n n.val 0#usize (by simp)
      refine ⟨out != core.num.Usize.MAX, ?_⟩
      unfold sockets.udp.UdpSockets.waiting sockets.udp.UdpSockets.first_waiting
        sockets.udp.UdpSockets.rows
      simp only [hcnt, ↓reduceIte, sim.count, Std.bind_ok, hone, hloop]

/-- Concrete discharge of `EgressCalls` combining `PollRankLower.egressCalls_lower_of_step_progress`,
`PollRankUdpPull.udp_pull_all_total_and_egressWork_le`, `UdpSockets.waiting` totality,
and one-step totality/preservation for `lower_step`, `tcp_turn`, and `udp_turn`. -/
theorem egress_calls_concrete
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool)
    (hUdpEntries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hUdpMeta : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUdpRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {udpCfg : Cfg} {udpRows : Usize} {udpFacts : Udp.Host.Facts}
    (hSendFacts : udpFacts.sendFacts = sendFactsOf udpCfg)
    {live : State → Prop}
    (retransPos : ∀ s, live s → 0 < s.ifaceState.stack.link.nd.retrans_ms.val)
    (liveUdp : ∀ s, live s →
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpRows s.sockets.udp.udp)
    (lowerStepOk : ∀ s, live s →
      ∃ went stack dev,
        iface.egress.InterfaceOf.lower_step driver s.ifaceState.stack now s.dev =
          ok (went, stack, dev) ∧
        live { s with ifaceState := { s.ifaceState with stack }, dev })
    (expireOk : ∀ s, live s → ∃ ip,
      fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) s.ifaceState.stack.ip
        s.ifaceState.stack.last_now = ok ip ∧ live (s.withIp ip))
    (setTcpNow : ∀ s, live s →
      live { s with sockets := { s.sockets with
        tcp := { s.sockets.tcp with now := s.ifaceState.stack.last_now } } })
    (tcpTurnOk : ∀ s udpMay changed, live s →
      ∃ went ifaceState dev socketSet marked,
        iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s.ifaceState now s.dev
          s.sockets udpMay changed = ok (went, ifaceState, dev, socketSet, marked) ∧
        live ⟨ifaceState, dev, socketSet⟩)
    (udpTurnOk : ∀ s tcpDue changed, live s →
      ∃ went ifaceState dev socketSet marked,
        iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s.ifaceState now s.dev
          s.sockets tcpDue changed = ok (went, ifaceState, dev, socketSet, marked) ∧
        live ⟨ifaceState, dev, socketSet⟩)
    (udpPullFrame : ∀ s us', live s →
      UdpSetPulled udp s.ifaceState.stack.last_now s.sockets.udp us' →
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpRows us'.udp →
      live { s with sockets := { s.sockets with udp := us' } }) :
    EgressCalls driver now tcp udp isIp udpEmpty tcpIdle live :=
  egress_calls_of_split
    { lowerDrain := egressCalls_lower_of_step_progress driver now retransPos lowerStepOk
      lowerStep := lowerStepOk
      expire := expireOk
      setTcpNow := setTcpNow
      udpWaiting := fun s hs => udp_waiting_total_of_sim udp hUdpRows s.sockets.udp (liveUdp s hs)
      tcpTurn := tcpTurnOk
      udpTurn := udpTurnOk
      udpPullAll := fun s hs => by
        obtain ⟨handed, us', ran, pulled, liveOut, _⟩ :=
          udp_pull_all_total_and_egressWork_le udp hUdpEntries hUdpMeta hUdpRows hSendFacts
            s.sockets.udp s.ifaceState.stack.last_now (liveUdp s hs)
        exact ⟨handed, us', ran, udpPullFrame s us' hs pulled liveOut⟩ }

/-- Concrete egress loop completion and `live` preservation, composing
`egress_calls_concrete` and `poll_egress_rank_concrete`. -/
theorem egress_loop_concrete
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) (tick : U64) (hTick : tick.val < U64.max)
    {tcpLaws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {tcpCookieKey : Option TcpCookieKey} {deviceMtu : U32}
    (hUdpEntries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hUdpMeta : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUdpRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {udpCfg : Cfg} {udpRows : Usize} {udpFacts : Udp.Host.Facts}
    (hSendFacts : udpFacts.sendFacts = sendFactsOf udpCfg)
    {live : State → Prop} {start : State} (before : Bool)
    (choice : EgressQueueChoice tcp start udpEmpty tcpIdle)
    (initial : live start)
    (liveClock : ∀ s, live s → s.ifaceState.stack.last_now = tick)
    (retransPos : ∀ s, live s → 0 < s.ifaceState.stack.link.nd.retrans_ms.val)
    (liveTcp : ∀ s, live s →
      TcpLive tcp.fictionet_layer_tcpmemoryMemoryInst tcpLaws tcpCfg tcpKey tcpCookieKey deviceMtu
        s.sockets.tcp.host)
    (liveUdp : ∀ s, live s →
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpRows s.sockets.udp.udp)
    (lowerStepOk : ∀ s, live s →
      ∃ went stack dev,
        iface.egress.InterfaceOf.lower_step driver s.ifaceState.stack now s.dev =
          ok (went, stack, dev) ∧
        live { s with ifaceState := { s.ifaceState with stack }, dev })
    (expireOk : ∀ s, live s → ∃ ip,
      fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) s.ifaceState.stack.ip
        s.ifaceState.stack.last_now = ok ip ∧ live (s.withIp ip))
    (setTcpNow : ∀ s, live s →
      live { s with sockets := { s.sockets with
        tcp := { s.sockets.tcp with now := s.ifaceState.stack.last_now } } })
    (tcpTurnOk : ∀ s udpMay changed, live s →
      ∃ went ifaceState dev socketSet marked,
        iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s.ifaceState now s.dev
          s.sockets udpMay changed = ok (went, ifaceState, dev, socketSet, marked) ∧
        live ⟨ifaceState, dev, socketSet⟩)
    (udpTurnOk : ∀ s tcpDue changed, live s →
      ∃ went ifaceState dev socketSet marked,
        iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s.ifaceState now s.dev
          s.sockets tcpDue changed = ok (went, ifaceState, dev, socketSet, marked) ∧
        live ⟨ifaceState, dev, socketSet⟩)
    (udpPullFrame : ∀ s us', live s →
      UdpSetPulled udp s.ifaceState.stack.last_now s.sockets.udp us' →
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpRows us'.udp →
      live { s with sockets := { s.sockets with udp := us' } }) :
    ∃ out changed, EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed ∧ live out :=
  let calls := egress_calls_concrete driver now tcp udp isIp udpEmpty tcpIdle
    hUdpEntries hUdpMeta hUdpRows hSendFacts retransPos liveUdp
    lowerStepOk expireOk setTcpNow tcpTurnOk udpTurnOk udpPullFrame
  egress_loop_of_ranked_progress before choice initial calls
    (poll_egress_rank_concrete driver now tcp udp isIp udpEmpty tcpIdle tick hTick
      hUdpEntries hUdpMeta hUdpRows hSendFacts calls liveClock retransPos liveTcp liveUdp)

/-- Concrete public `InterfaceOf.poll` completion with the rank obligation
discharged directly by `poll_egress_rank_concrete`. -/
theorem public_poll_concrete
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {tcpIdle : Bool} {tick : U64} (hTick : tick.val < U64.max)
    {tcpLaws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {tcpCookieKey : Option TcpCookieKey} {deviceMtu : U32}
    (hUdpEntries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hUdpMeta : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUdpRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {udpCfg : Cfg} {udpRows : Usize} {udpFacts : Udp.Host.Facts}
    (hSendFacts : udpFacts.sendFacts = sendFactsOf udpCfg)
    {live : State → Prop} {start : State} {timestamp : time.Instant}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (prepared : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (choice : EgressQueueChoice tcp input.state input.udpEmpty tcpIdle)
    (initial : live input.state)
    (liveClock : ∀ s, live s → s.ifaceState.stack.last_now = tick)
    (retransPos : ∀ s, live s → 0 < s.ifaceState.stack.link.nd.retrans_ms.val)
    (liveTcp : ∀ s, live s →
      TcpLive tcp.fictionet_layer_tcpmemoryMemoryInst tcpLaws tcpCfg tcpKey tcpCookieKey deviceMtu
        s.sockets.tcp.host)
    (liveUdp : ∀ s, live s →
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpRows s.sockets.udp.udp)
    (lowerStepOk : ∀ s, live s →
      ∃ went stack dev,
        iface.egress.InterfaceOf.lower_step driver s.ifaceState.stack input.now s.dev =
          ok (went, stack, dev) ∧
        live { s with ifaceState := { s.ifaceState with stack }, dev })
    (expireOk : ∀ s, live s → ∃ ip,
      fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) s.ifaceState.stack.ip
        s.ifaceState.stack.last_now = ok ip ∧ live (s.withIp ip))
    (setTcpNow : ∀ s, live s →
      live { s with sockets := { s.sockets with
        tcp := { s.sockets.tcp with now := s.ifaceState.stack.last_now } } })
    (tcpTurnOk : ∀ s udpMay changed, live s →
      ∃ went ifaceState dev socketSet marked,
        iface.egress.InterfaceOf.tcp_turn input.isIp driver tcp udp s.ifaceState input.now s.dev
          s.sockets udpMay changed = ok (went, ifaceState, dev, socketSet, marked) ∧
        live ⟨ifaceState, dev, socketSet⟩)
    (udpTurnOk : ∀ s tcpDue changed, live s →
      ∃ went ifaceState dev socketSet marked,
        iface.egress.InterfaceOf.udp_turn input.isIp driver tcp udp s.ifaceState input.now s.dev
          s.sockets tcpDue changed = ok (went, ifaceState, dev, socketSet, marked) ∧
        live ⟨ifaceState, dev, socketSet⟩)
    (udpPullFrame : ∀ s us', live s →
      UdpSetPulled udp s.ifaceState.stack.last_now s.sockets.udp us' →
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpRows us'.udp →
      live { s with sockets := { s.sockets with udp := us' } })
    (sweep : ∀ mid changed, EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty
      input.state mid input.received changed → live mid →
      ∃ swept outSockets,
        sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, outSockets) ∧
        live { mid with sockets := outSockets }) :
    ∃ out answer, iface.InterfaceOf.poll driver tcp udp
      start.ifaceState timestamp start.dev start.sockets = ok (answer, out.toTuple) ∧ live out :=
  let calls := egress_calls_concrete driver input.now tcp udp input.isIp input.udpEmpty tcpIdle
    hUdpEntries hUdpMeta hUdpRows hSendFacts retransPos liveUdp
    lowerStepOk expireOk setTcpNow tcpTurnOk udpTurnOk udpPullFrame
  public_poll_of_ranked_progress prepared choice initial calls
    (poll_egress_rank_concrete driver input.now tcp udp input.isIp input.udpEmpty tcpIdle tick hTick
      hUdpEntries hUdpMeta hUdpRows hSendFacts calls liveClock retransPos liveTcp liveUdp)
    sweep

#print axioms transportRankSpec_concrete
#print axioms poll_egress_rank_concrete
#print axioms egress_calls_concrete
#print axioms egress_loop_concrete
#print axioms public_poll_concrete

end StackGlue.Poll
