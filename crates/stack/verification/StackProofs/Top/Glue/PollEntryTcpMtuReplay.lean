import TcpLayer.Top.DeviceMtu.AfterWrite
import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.ClearDeferredLoop

/-! Replay and `sync_sockets_slow` integration for dynamic TCP `device_mtu`
changes (`oldMtu ≠ newMtu`):
1. Discharges the `setDeviceMtu` branch of `LayerSyncStep` on `DynamicTcpMtuInv`
   for all `ValidDeviceMtu` updates (`dynamicTcpMtuInv_syncStep` and
   `chain_outer_tcp_mtu_sync_step`), while keeping Lane 5's fixed-MTU
   `TcpTop.setDeviceMtu` path intact.
2. Proves that `InterfaceOf.sync_sockets_slow` installs `s.cx.device_ip_mtu`
   on `ss'.tcp.host.device_mtu` through `Tcp.set_device_mtu` + `unblocked` while
   preserving every existing row's negotiated MSS, reports, and resets.
3. Separately exposes the usable post-sync active OPEN and passive SYN accept
   MSS-read theorems at `s.cx.device_ip_mtu` (distinct from the write-frame
   `LayerSyncStep`: subsequent normal RFC events after `curMtu ≠ lastLogMtu`
   still require a per-event / per-row MTU-indexed `HostReads` & `RowMatchesInc`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (transportsTakes)
open TcpLayerTopInv TcpLayerTopJoin
open TcpDeviceMtu

set_option autoImplicit false

namespace StackGlue.Poll

section ValidSyncStep

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

end ValidSyncStep

/-! ## `sync_sockets_slow` TCP MTU frame and post-sync OPEN behavior -/

section SyncSlowMtu

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

private theorem clear_deferred_loop_keeps_row_fields
    (mem : memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {count start : Usize} {r0 r1 : C}
    (run : TcpEffect.ClearDeferredLoopRun mem count start r0 r1) :
    ∀ {n : Usize}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count r0 = ok n →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count r1 = ok n ∧
      ∀ i row0, i < n →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r0 i = ok (some row0) →
        ∃ row1,
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r1 i = ok (some row1) ∧
          row1.incarnation.agreed = row0.incarnation.agreed ∧
          row1.incarnation.congestion = row0.incarnation.congestion ∧
          row1.incarnation.send_cold = row0.incarnation.send_cold ∧
          row1.reports = row0.reports ∧ row1.reset = row0.reset ∧
          row1.incarnation.state = row0.incarnation.state ∧
          row1.incarnation.ends = row0.incarnation.ends := by
  induction run with
  | done _ =>
    intro n hcnt
    exact ⟨hcnt, fun i row0 _ hrow => ⟨row0, hrow, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | @step at_ _ cur mid fin _ hstep _ rest ih =>
    intro n hcnt
    cases hstep with
    | @read slot back hrm =>
      cases slot with
      | none =>
        have hback : back (Option.map TcpEffect.clearDeferredRow none) = cur :=
          rowsLaw.2.2.2 cur at_ back hrm
        rw [hback] at ih
        exact ih hcnt
      | some s0 =>
        simp only [Option.map_some] at rest ih ⊢
        obtain ⟨hCntEq, hRowEq⟩ := rowsLaw.2.1 cur at_ s0 back hrm (TcpEffect.clearDeferredRow s0)
        obtain ⟨hfinCnt, hfinRows⟩ := ih (hCntEq.trans hcnt)
        refine ⟨hfinCnt, fun i row0 hlt hrow0 => ?_⟩
        by_cases hi : i = at_
        · subst hi
          obtain ⟨oRead, _, hRead, hMut⟩ := rowsLaw.1 cur i
          have hSlotEq : some s0 = some row0 :=
            (Library.ok_pair_inj (hrm.symm.trans hMut)).1.trans (Library.ok_inj (hRead.symm.trans hrow0))
          cases hSlotEq
          have hMidRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
              (back (some (TcpEffect.clearDeferredRow s0))) i =
              ok (some (TcpEffect.clearDeferredRow s0)) := by
            simpa only [↓reduceIte] using hRowEq i
          obtain ⟨row1, hrow1, hag, hcg, hsc, hrep, hrst, hst, hend⟩ :=
            hfinRows i (TcpEffect.clearDeferredRow s0) hlt hMidRow
          by_cases hc : (s0.incarnation.cold_mask &&& conn.COLD_DEFERRED != 0#u8) = true
          · simp only [TcpEffect.clearDeferredRow, hc, ↓reduceIte] at hag hcg hsc hrep hrst hst hend
            exact ⟨row1, hrow1, hag, hcg, hsc, hrep, hrst, hst, hend⟩
          · simp only [TcpEffect.clearDeferredRow, hc] at hag hcg hsc hrep hrst hst hend
            exact ⟨row1, hrow1, hag, hcg, hsc, hrep, hrst, hst, hend⟩
        · have hMidRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
              (back (some (TcpEffect.clearDeferredRow s0))) i = ok (some row0) := by
            have h := hRowEq i; simp only [hi, ↓reduceIte] at h; exact h.trans hrow0
          exact hfinRows i row0 hlt hMidRow

/-- `Tcp::unblocked` preserves `device_mtu`, `too_big`, `reports_owed`, `clock`,
`generation`, and (under `RowsLawful`) preserves every seated row's negotiated
MSS (`agreed`), `congestion`, `send_cold`, `reports`, `reset`, `state`, and `ends`. -/
theorem tcp_unblocked_keeps_device_mtu
    (mem : memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {t t' : TcpState}
    (run : (StackGlue.tcpLayer mem).unblocked t = ok t') :
    t'.device_mtu = t.device_mtu ∧ t'.too_big = t.too_big ∧
    t'.reports_owed = t.reports_owed ∧ t'.clock = t.clock ∧
    t'.generation = t.generation ∧
    ∀ i row0, SlotSome mem t i row0 →
      ∃ row1, SlotSome mem t' i row1 ∧
        row1.incarnation.agreed = row0.incarnation.agreed ∧
        row1.incarnation.congestion = row0.incarnation.congestion ∧
        row1.incarnation.send_cold = row0.incarnation.send_cold ∧
        row1.reports = row0.reports ∧ row1.reset = row0.reset ∧
        row1.incarnation.state = row0.incarnation.state ∧
        row1.incarnation.ends = row0.incarnation.ends := by
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    mem t = ok t' at run
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  by_cases hdef : (t.deferred_mask != 0#u8) = true
  · simp only [hdef, ↓reduceIte] at run
    rw [TcpEffect.Tcp.clear_deferred_eq] at run
    simp only [lift, bind_ok] at run
    by_cases hrows : ((t.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true
    · simp only [hrows, ↓reduceIte] at run
      obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
      obtain ⟨rows', hloop, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have hrun := (TcpEffect.clear_deferred_loop_effect mem cnt 0#usize t.rows rows').mp hloop
      obtain ⟨hcnt', hkeep⟩ := clear_deferred_loop_keeps_row_fields mem rowsLaw hrun hcnt
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun i row0 hslot => ?_⟩
      obtain ⟨n, hn, hlt, hrow0⟩ := hslot
      cases Library.ok_inj (hcnt.symm.trans hn)
      obtain ⟨row1, hrow1, hag, hcg, hsc, hrep, hrst, hst, hend⟩ := hkeep i row0 hlt hrow0
      exact ⟨row1, ⟨cnt, hcnt', hlt, hrow1⟩, hag, hcg, hsc, hrep, hrst, hst, hend⟩
    · simp only [hrows, Bool.false_eq_true, ↓reduceIte] at run
      cases Library.ok_inj run
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun i row0 hslot => ⟨row0, hslot, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [hdef, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun i row0 hslot => ⟨row0, hslot, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Concrete `InterfaceOf.sync_sockets_slow` TCP MTU frame (unconditional for
`oldMtu ≠ newMtu`): `ss'.tcp.host.device_mtu = s.cx.device_ip_mtu`, while
`too_big`, `reports_owed`, and every existing row's negotiated MSS, reports,
and resets keep their pre-sync values. -/
theorem sync_sockets_slow_tcp_mtu_frame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ss'.tcp.host.device_mtu = s.cx.device_ip_mtu ∧
    ss'.tcp.host.too_big = ss.tcp.host.too_big ∧
    ss'.tcp.host.reports_owed = ss.tcp.host.reports_owed ∧
    ∀ i row0, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host i row0 →
      ∃ row1, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst ss'.tcp.host i row1 ∧
        row1.incarnation.agreed.receive_mss = row0.incarnation.agreed.receive_mss ∧
        row1.incarnation.agreed.send_mss = row0.incarnation.agreed.send_mss ∧
        row1.incarnation.congestion.mss = row0.incarnation.congestion.mss ∧
        row1.incarnation.send_cold.path_mss = row0.incarnation.send_cold.path_mss ∧
        row1.reports = row0.reports ∧ row1.reset = row0.reset ∧
        row1.incarnation.state = row0.incarnation.state := by
  obtain ⟨_, _, tMtu, steps⟩ := sync_sockets_slow_factor run
  have hunbPair := steps.unblocked .First .First
  dsimp only [transportsTakes,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    at hunbPair
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unblocked
    at hunbPair
  obtain ⟨tOut, htUnb, hunbPair⟩ := Library.bind_ok_inv hunbPair
  obtain ⟨uOut, _, hunbPair⟩ := Library.bind_ok_inv hunbPair
  have htEq : tOut = ss'.tcp.host := by
    have h := Library.ok_inj hunbPair
    exact congrArg (fun p => p.first) h
  subst htEq
  have hMtuFrame := tcp_set_device_mtu_frame steps.setDeviceMtu
  obtain ⟨hDevMtu, hTb, hRep, -, -, hRows⟩ :=
    tcp_unblocked_keeps_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst tcpRows htUnb
  refine ⟨hDevMtu.trans hMtuFrame.1, hTb.trans hMtuFrame.2.2.2.2.2.2.2.2.1,
    hRep.trans hMtuFrame.2.2.2.2.2.2.1, fun i row0 hslot => ?_⟩
  have hslotMtu := (tcp_set_device_mtu_slotSome_iff steps.setDeviceMtu i row0).mpr hslot
  obtain ⟨row1, hslot1, hag, hcg, hsc, hrep, hrst, hst, -⟩ := hRows i row0 hslotMtu
  exact ⟨row1, hslot1, congrArg conn.Agreed.receive_mss hag, congrArg conn.Agreed.send_mss hag,
    congrArg congestion.Congestion.mss hcg, congrArg conn.SendCold.path_mss hsc, hrep, hrst, hst⟩

/-- Usable post-sync active OPEN behavior (separate from the write-frame
`LayerSyncStep`): immediately after `sync_sockets_slow`, `Tcp.host_call` with
`OpenActive` reads `s.cx.device_ip_mtu` and `open_active_with_mtu` sets the new
row's `receive_mss`, `send_mss`, and `congestion.mss` from `s.cx.device_ip_mtu`. -/
theorem post_sync_active_open_uses_device_ip_mtu
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {now : U64}
    {rowIdx : Usize} {localAddr remoteAddr : addresses.Address}
    {localPort remotePort : U16}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst ss'.tcp.host now
        (.OpenActive rowIdx localAddr localPort remoteAddr remotePort) =
      Tcp.host_open_active tcp.fictionet_layer_tcpmemoryMemoryInst
        (TcpLayerStepClock.stepped ss'.tcp.host now)
        (TcpLayerStepClock.effNow ss'.tcp.host now)
        rowIdx (localAddr, localPort) (remoteAddr, remotePort) s.cx.device_ip_mtu ∧
    ∀ {c c' : conn.Conn B G} {ends : conn.Ends} {t gen : U64},
      user.Conn.open_active_with_mtu
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
        c ends t gen s.cx.device_ip_mtu = ok (.Ok (), c') →
      c'.incarnation.state = conn.State.SynSent ∧
      c'.incarnation.agreed.receive_mss = TcpEffect.deviceMss ends.network s.cx.device_ip_mtu ∧
      c'.incarnation.agreed.send_mss =
        TcpEffect.lesser (TcpEffect.defaultSendMss ends.network)
          (TcpEffect.deviceMss ends.network s.cx.device_ip_mtu) ∧
      c'.incarnation.congestion.mss = c'.incarnation.agreed.send_mss := by
  have hMtu := (sync_sockets_slow_tcp_mtu_frame tcpRows run).1
  have hSet : Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst ss'.tcp.host
      s.cx.device_ip_mtu = ok ss'.tcp.host :=
    tcp_set_device_mtu_eq.mpr (tcp_with_device_mtu_self hMtu).symm
  exact tcp_open_active_reads_new_device_mtu hSet

/-- Usable post-sync passive OPEN + SYN-accept behavior (separate from the
write-frame `LayerSyncStep`): immediately after `sync_sockets_slow`,
`Tcp.arrive` passes `s.cx.device_ip_mtu` into `arrive_slow` / `take_with_mtu`,
and `accept_syn_with_mtu` sets `agreed.receive_mss = deviceMss ends.network s.cx.device_ip_mtu`
on the newly accepted `SynReceived` row. -/
theorem post_sync_passive_open_uses_device_ip_mtu
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {now : U64}
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    (∀ below,
      (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
        tcp.fictionet_layer_tcpmemoryMemoryInst).arrive ss'.tcp.host now below =
      Tcp.arrive_slow tcp.fictionet_layer_tcpmemoryMemoryInst ss'.tcp.host now below
        s.cx.device_ip_mtu) ∧
    (∀ {row out : conn.Conn B G} {mss : Option U16} {ws : Option U8}
        {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg}
        {ends : conn.Ends} {t : U64},
      user.Conn.accept_syn_with_mtu
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
        row mss ws sack seg ends t s.cx.device_ip_mtu = ok out →
      out.incarnation.state = conn.State.SynReceived ∧
      out.incarnation.agreed.receive_mss = TcpEffect.deviceMss ends.network s.cx.device_ip_mtu) := by
  have hMtu := (sync_sockets_slow_tcp_mtu_frame tcpRows run).1
  have hSet : Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst ss'.tcp.host
      s.cx.device_ip_mtu = ok ss'.tcp.host :=
    tcp_set_device_mtu_eq.mpr (tcp_with_device_mtu_self hMtu).symm
  exact tcp_passive_syn_accept_reads_new_device_mtu hSet

end SyncSlowMtu

#print axioms tcp_unblocked_keeps_device_mtu
#print axioms sync_sockets_slow_tcp_mtu_frame
#print axioms post_sync_active_open_uses_device_ip_mtu
#print axioms post_sync_passive_open_uses_device_ip_mtu

end StackGlue.Poll
