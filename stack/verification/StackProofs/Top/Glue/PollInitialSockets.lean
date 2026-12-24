import StackProofs.Top.Glue.PollStateInvariant
import FictionetStack.Groups.sockets_Capacities
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Tcp.New
import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Lemmas.Start.ResolutionWaiters
import TcpLayer.Top.Join.ResolutionSettleMeets
import UdpLayer.Step.New
import UdpLayer.Top.CallForm
import StackProofs.Effect.Stack.SocketSetNew

/-! Initial transport and socket-set invariants established directly by
`SocketSet::new`, `Tcp::new` (plus optional cookie key and device MTU), and
`Udp::new`, using only standard row and slice storage laws. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "udpRowOps" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Concrete field equalities guaranteed by a succeeding `SocketSet::new`,
without requiring any storage law. -/
structure SocketSetNewFields
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (tcpHost : fictionet_layer_tcp.Tcp TM B G C O)
    (udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr)
    (ss : Sockets) : Prop where
  tcpHostEq : ss.tcp.host = tcpHost
  udpLayerEq : ss.udp.udp = udpLayer
  tcpCount : ss.tcp.count = 0#usize
  tcpNow : ss.tcp.now = 0#u64
  tcpDueAt : ss.tcp.due_at = core.num.U64.MAX
  tcpInput : ss.tcp.input = false
  tcpTouched : ss.tcp.touched = false
  tcpCalled : ss.tcp.called = false
  tcpReported : ss.tcp.reported = false
  tcpPending : ss.tcp.pending = false
  tcpEpoch : ss.tcp.epoch = 0#u64
  tcpRoomGiven : ss.tcp.room_given = false
  udpCount : ss.udp.count = 0#usize
  udpPayload4Max : ss.udp.payload4_max = core.num.Usize.MAX
  udpPayload6Max : ss.udp.payload6_max = core.num.Usize.MAX
  configGen : ss.config_gen = 0#u64
  arrivedChanged : ss.arrived_changed = false
  /-- The sizes the set tells are the layers'. -/
  tcpTold : fictionet_layer_tcp.Tcp.buffer_sizes tcp.fictionet_layer_tcpmemoryMemoryInst tcpHost =
    ok { receive_bytes := ss.tcp.receive_bytes, send_bytes := ss.tcp.send_bytes }
  udpTold : ∃ config, fictionet_layer_udp.Udp.impl.config udp.fictionet_layer_udpmemoryMemoryInst udpLayer = ok config ∧
    ss.udp.queue_entries = config.entries ∧ ss.udp.queue_bytes = config.payload_bytes
  udpQuiet : ss.udp_quiet = false
  tcpRowsCount : ∃ n,
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      ss.tcp.host.rows = ok n
  udpRowsCount : ∃ n,
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      ss.udp.udp.rows = ok n

private theorem tcp_entries_match_true_shape
    {ts ts' : sockets.tcp.TcpSockets TM TE B G C O}
    (h : sockets.tcp.TcpSockets.entries_match tcp ts = ok (true, ts')) :
    ∃ entries', ts' = { ts with entries := entries' } := by
  unfold sockets.tcp.TcpSockets.entries_match at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨entries, back⟩, -, h⟩ := Library.bind_ok_inv h
  change (if (entries.len != _) = true then _ else _) = ok (true, ts') at h
  split at h
  · cases (Prod.mk.inj (Library.ok_inj h)).1
  · obtain ⟨entries1, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
    exact ⟨back entries1, rfl⟩

private theorem udp_entries_match_true_shape
    {us us' : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (h : sockets.udp.UdpSockets.entries_match udp us = ok (true, us')) :
    ∃ entries', us' = { us with entries := entries' } := by
  unfold sockets.udp.UdpSockets.entries_match at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨entries, back⟩, -, h⟩ := Library.bind_ok_inv h
  change (if (entries.len != _) = true then _ else _) = ok (true, us') at h
  split at h
  · cases (Prod.mk.inj (Library.ok_inj h)).1
  · obtain ⟨entries1, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
    exact ⟨back entries1, rfl⟩

/-- Extract all concrete fields of a freshly constructed `SocketSet`. -/
theorem socket_set_new_fields
    {id : U32} {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (hNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss)) :
    SocketSetNewFields tcp udp tcpHost udpLayer ss := by
  obtain ⟨_, _, tcp2, udp2, nT, _, nU, _, made, madeU, hTcpMatch, hUdpMatch, hRowsT, _, hRowsU, _, _, _,
    ⟨_, queues, tcpTold, udpTold, rfl⟩, rfl⟩ :=
    StackEffect.socketSet_new_ok_iff.mp hNew
  obtain rfl := Library.ok_inj made
  obtain rfl := Library.ok_inj madeU
  obtain ⟨eT, hTcp2⟩ := tcp_entries_match_true_shape hTcpMatch
  obtain ⟨eU, hUdp2⟩ := udp_entries_match_true_shape hUdpMatch
  have hCntT : (rowOps).count tcp2.host.rows = ok nT := by
    unfold sockets.tcp.TcpSockets.rows fictionet_layer_tcp.Tcp.memory at hRowsT
    simpa only [Std.bind_ok] using hRowsT
  have hCntU : (udpRowOps).count udp2.udp.rows = ok nU := by
    unfold sockets.udp.UdpSockets.rows at hRowsU
    exact hRowsU
  refine ⟨by rw [hTcp2], by rw [hUdp2], by rw [hTcp2], by rw [hTcp2], by rw [hTcp2],
    by rw [hTcp2], by rw [hTcp2], by rw [hTcp2], by rw [hTcp2], by rw [hTcp2],
    by rw [hTcp2], by rw [hTcp2], by rw [hUdp2], by rw [hUdp2], by rw [hUdp2],
    rfl, rfl, by rw [hTcp2] at tcpTold ⊢; exact tcpTold,
    ⟨queues, by rw [hUdp2] at udpTold; exact udpTold, by rw [hUdp2], by rw [hUdp2]⟩, rfl, ⟨nT, hCntT⟩, ⟨nU, hCntU⟩⟩

private theorem tcp_new_raw_fields
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {tcp₀ : fictionet_layer_tcp.Tcp TM B G C O}
    (hTRows : RowsLawful rowOps)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀)) :
    tcp₀.too_big = none ∧
    tcp₀.reports_owed = false ∧
    tcp₀.prepared = .Nothing ∧
    tcp₀.clock = 0#u64 ∧
    tcp₀.owed_len = 0#usize ∧
    tcp₀.deferred_mask = 0#u8 ∧
    ∃ count, (rowOps).count tcp₀.rows = ok count ∧
      ∀ (i : Usize) row, i < count → (rowOps).row tcp₀.rows i = ok (some row) →
        row.owes = false ∧ row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR := by
  rw [TcpEffect.Tcp.new_eq] at startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  obtain ⟨count, counted, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  dsimp only at startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · obtain ⟨table, reset, startTcp⟩ := Library.bind_ok_inv startTcp
    obtain rfl := Option.some.inj (Library.ok_inj startTcp)
    obtain ⟨countRead, seated⟩ := TcpLayerTopStart.reset_rows_spec hTRows counted reset
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, count, countRead, fun i row hi present => ?_⟩
    obtain ⟨orig, _, cleared⟩ := seated i hi row present
    have hSpec := TcpLayerTopStart.reset_closed_in_place_spec _ _ _ _ orig row cleared
    refine ⟨hSpec.2.1, ?_⟩
    have hTimers : row.incarnation.timers = fictionet_layer_tcp.conn.Timers.NONE := hSpec.2.2.2.2.2.1
    rw [hTimers, fictionet_layer_tcp.conn.Timers.NONE_eq]
  · cases Library.ok_inj startTcp

/-- Initial TCP host fields after `Tcp::new`, optional cookie key installation,
and `Tcp::set_device_mtu`, using only `RowsLawful`. -/
theorem tcp_new_initial_fields
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    (hTRows : RowsLawful rowOps)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost) :
    tcpHost.too_big = none ∧
    tcpHost.reports_owed = false ∧
    tcpHost.prepared = .Nothing ∧
    tcpHost.clock = 0#u64 ∧
    tcpHost.owed_len = 0#usize ∧
    tcpHost.deferred_mask = 0#u8 ∧
    tcpHost.device_mtu = deviceMtu ∧
    ∃ count, (rowOps).count tcpHost.rows = ok count ∧
      ∀ (i : Usize) row, i < count → (rowOps).row tcpHost.rows i = ok (some row) →
        row.owes = false ∧ row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR := by
  have hRaw := tcp_new_raw_fields (tcp := tcp) hTRows startTcp
  have hDev : tcpHost = { tcp₁ with device_mtu := deviceMtu } := by
    unfold fictionet_layer_tcp.Tcp.set_device_mtu at onDevice
    exact (Library.ok_inj onDevice).symm
  have hInst :
      tcp₁.too_big = tcp₀.too_big ∧
      tcp₁.reports_owed = tcp₀.reports_owed ∧
      tcp₁.prepared = tcp₀.prepared ∧
      tcp₁.clock = tcp₀.clock ∧
      tcp₁.owed_len = tcp₀.owed_len ∧
      tcp₁.deferred_mask = tcp₀.deferred_mask ∧
      tcp₁.rows = tcp₀.rows := by
    cases cookieKey with
    | none =>
      change tcp₁ = tcp₀ at installed
      subst installed
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some k =>
      change fictionet_layer_tcp.Tcp.set_cookie_key Tcp tcp₀ { seed := k } = ok tcp₁ at installed
      rw [TcpEffect.set_cookie_key_eq] at installed
      obtain rfl := (Library.ok_inj installed).symm
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hDev]
  exact ⟨hInst.1.trans hRaw.1, hInst.2.1.trans hRaw.2.1, hInst.2.2.1.trans hRaw.2.2.1,
    hInst.2.2.2.1.trans hRaw.2.2.2.1, hInst.2.2.2.2.1.trans hRaw.2.2.2.2.1,
    hInst.2.2.2.2.2.1.trans hRaw.2.2.2.2.2.1, rfl,
    by rw [hInst.2.2.2.2.2.2]; exact hRaw.2.2.2.2.2.2⟩

/-- Initial TCP open-resolution-with-settle invariant from `Tcp::new`, optional
cookie key installation, and `Tcp::set_device_mtu`. -/
theorem tcp_new_open_resolution_with_settle_start
    (hTBuf : SliceLawful (Tcp).coreconvertAsRefSelf_BufferSliceU8Inst
      (Tcp).coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : SliceLawful (Tcp).coreconvertAsRefSelf_RunsSliceRunInst
      (Tcp).coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : RowsLawful rowOps)
    (hTOwed : SliceLawful (Tcp).coreconvertAsRefSelf_OwedSliceOwedInst
      (Tcp).coreconvertAsMutSelf_OwedSliceOwedInst)
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (mtuRange : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535)) :
    let laws : TcpLayerTopInv.TcpStorageLaws Tcp := ⟨hTBuf, hTRuns, hTRows, hTOwed⟩
    TcpLayerTopRowsInvPlus.TcpTopInvPlus Tcp laws tcpCfg tcpKey cookieKey deviceMtu tcpHost [] [] ∧
    TcpLayerTop.RowsUntagged Tcp tcpHost.rows ∧
    TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp laws tcpCfg tcpKey cookieKey deviceMtu
      tcpHost [] [] := by
  intro laws
  have hTop := TcpLayerTopStart.tcp_new_inv_plus_keyed Tcp hTBuf hTRuns hTRows hTOwed
    tcpCfg tcpArenas tcpKey tcp₀ tcp₁ startTcp cookieKey deviceMtu installed tcpHost onDevice mtuRange
  have hUntag := (TcpLayerTopJoin.RowsUntagged.on_cookie_key
    (TcpLayerTop.RowsUntagged.of_new hTRows startTcp) installed).on_device onDevice
  exact ⟨hTop, hUntag, TcpLayerTopJoin.OpenResolutionRelWithSettle.start hTop hUntag⟩

/-- Convert standard `RowsLawful` into `UdpLayerSim.RowsOk`. -/
theorem udp_new_rowsOk (hURows : RowsLawful udpRowOps) :
    UdpLayerSim.RowsOk udpRowOps := by
  obtain ⟨agree, write, past, noneBack⟩ := hURows
  exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩

/-- A successful UDP constructor resets each present row and preserves its backing slices. -/
theorem udp_new_initial_rows
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr}
    (hURows : RowsLawful udpRowOps)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer)) :
    udpLayer.too_big = none ∧
    udpLayer.chosen = core.num.Usize.MAX ∧
    udpLayer.send_error = none ∧
    udpLayer.deferred_at = core.num.U64.MAX ∧
    ∃ n, (udpRowOps).count udpLayer.rows = ok n ∧
      ∀ (i : Usize) sock, i < n → (udpRowOps).row udpLayer.rows i = ok (some sock) →
        ∃ old, (udpRowOps).row udpArenas.rows i = ok (some old) ∧
          sock = { UdpQueue.closed old with
            deferred := false, tx := UdpQueue.cleared old.tx, wait_v6 := .None } := by
  have hRowsOk := udp_new_rowsOk (udp := udp) hURows
  unfold fictionet_layer_udp.Udp.new at startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  obtain ⟨count, hCnt, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · obtain ⟨rows', hLoop, startUdp⟩ := Library.bind_ok_inv startUdp
    obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
    obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
    obtain rfl := Option.some.inj (Library.ok_inj startUdp)
    obtain ⟨rows₁, hnl⟩ := UdpLayerSim.new_loop_spec Udp hRowsOk count count.val 0#usize
      udpArenas.rows (by simp) (by simp) hCnt
    obtain rfl := Library.ok_inj (hnl.loop.symm.trans hLoop)
    refine ⟨rfl, rfl, rfl, rfl, count, hnl.row_count, fun i sock hi hRead => ?_⟩
    obtain ⟨old, _, hAcc⟩ := hRowsOk.law.agree udpArenas.rows i
    obtain ⟨hAbsent, hReset⟩ := hnl.after i (Nat.zero_le _) hi
    cases old with
    | none =>
      rw [hAbsent hAcc.row] at hRead
      cases Library.ok_inj hRead
    | some sock0 =>
      have hEq := Option.some.inj (Library.ok_inj ((hReset sock0 hAcc.row).symm.trans hRead))
      exact ⟨sock0, hAcc.row, hEq.symm⟩
  · cases Library.ok_inj startUdp

/-- Initial UDP layer fields from `Udp::new`, including `chosen = Usize.MAX`,
`too_big = none`, row count, and empty TX queues on every slot. -/
theorem udp_new_initial_fields
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr}
    (hURows : RowsLawful udpRowOps)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer)) :
    udpLayer.too_big = none ∧
    udpLayer.chosen = core.num.Usize.MAX ∧
    udpLayer.send_error = none ∧
    udpLayer.deferred_at = core.num.U64.MAX ∧
    ∃ n, (udpRowOps).count udpLayer.rows = ok n ∧
      ∀ (i : Usize) sock, i < n → (udpRowOps).row udpLayer.rows i = ok (some sock) →
        sock.tx.len = 0#usize := by
  obtain ⟨tooBig, chosen, error, deferred, count, countRows, resetRows⟩ :=
    udp_new_initial_rows (udp := udp) hURows startUdp
  refine ⟨tooBig, chosen, error, deferred, count, countRows, ?_⟩
  intro i sock inside read
  obtain ⟨old, _, rfl⟩ := resetRows i sock inside read
  exact UdpQueue.cleared_len old.tx

private theorem far_eq_u64_max : fictionet_layer_tcp.seq.FAR = core.num.U64.MAX := by
  apply UScalar.eq_of_val_eq
  rw [fictionet_layer_tcp.seq.FAR_val]
  rfl

/-- Freshly constructed TCP sockets satisfy `TcpDueCacheRaw` at every timestamp. -/
theorem socket_set_new_tcp_due_cache_raw
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (hTRows : RowsLawful rowOps)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (hNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss))
    (tick : U64) :
    TcpDueCacheRaw tcp ss.tcp tick := by
  have hS := socket_set_new_fields hNew
  obtain ⟨_, _, _, _, hOwed, hDef, _, count, hCnt, hRows⟩ :=
    tcp_new_initial_fields (tcp := tcp) hTRows startTcp installed onDevice
  refine Or.inr (Or.inr (Or.inr ⟨by rw [hS.tcpHostEq]; exact hOwed,
    by rw [hS.tcpHostEq]; exact hDef, count, by rw [hS.tcpHostEq]; exact hCnt,
    fun i row hi hRead => ?_⟩))
  rw [hS.tcpHostEq] at hRead
  obtain ⟨hOwes, hWake⟩ := hRows i row hi hRead
  refine ⟨hOwes, ?_⟩
  rw [hS.tcpDueAt, hWake, far_eq_u64_max]

/-- Freshly constructed TCP sockets satisfy `TcpDueCacheOk` at every timestamp. -/
theorem socket_set_new_tcp_due_cache_ok
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (hTRows : RowsLawful rowOps)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (hNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss))
    (tick : U64) :
    TcpDueCacheOk tcp ss.tcp tick := by
  have hS := socket_set_new_fields hNew
  obtain ⟨_, _, hPrep, hClock, hOwed, hDef, _, count, hCnt, hRows⟩ :=
    tcp_new_initial_fields (tcp := tcp) hTRows startTcp installed onDevice
  by_cases hGe : ss.tcp.due_at ≤ tick
  · exact Or.inl hGe
  · have hLt : tick < ss.tcp.due_at := not_le.mp hGe
    have hClockZero : ss.tcp.host.clock = 0#u64 := by rw [hS.tcpHostEq]; exact hClock
    have hZeroLtFar : (0#u64 : U64) < fictionet_layer_tcp.seq.FAR := by
      change (0#u64 : U64).val < fictionet_layer_tcp.seq.FAR.val
      rw [fictionet_layer_tcp.seq.FAR_val]
      decide
    refine Or.inr ⟨hLt, by rw [hS.tcpHostEq]; exact hPrep,
      by rw [hClockZero]; exact Nat.zero_le _,
      Or.inr (Or.inr (Or.inl ⟨count, by rw [hS.tcpHostEq]; exact hCnt,
        by rw [hS.tcpHostEq]; exact hOwed, by rw [hS.tcpHostEq]; exact hDef,
        fun i row hi hRead => ?_⟩))⟩
    rw [hS.tcpHostEq] at hRead
    obtain ⟨hOwes, hWake⟩ := hRows i row hi hRead
    refine ⟨hOwes, ?_, ?_⟩
    · rw [hWake, far_eq_u64_max, ← hS.tcpDueAt]
      exact hLt
    · rw [hClockZero, hWake]
      exact hZeroLtFar

/-- Freshly constructed UDP sockets satisfy all poll-entry UDP guard invariants. -/
theorem socket_set_new_udp_entry_guards
    {id : U32} {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (hURows : RowsLawful udpRowOps)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer))
    (hNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss)) :
    ss.udp.udp.too_big = none ∧
    ss.udp.udp.chosen = core.num.Usize.MAX ∧
    (∃ n, (udpRowOps).count ss.udp.udp.rows = ok n) ∧
    UdpNoNamedEmpty udp ss.udp ∧
    UdpQuietCacheOk udp ss := by
  have hS := socket_set_new_fields hNew
  obtain ⟨hTooBig, hChosen, _, _, n, hCnt, hEmpty⟩ :=
    udp_new_initial_fields (udp := udp) hURows startUdp
  refine ⟨by rw [hS.udpLayerEq]; exact hTooBig, by rw [hS.udpLayerEq]; exact hChosen,
    ⟨n, by rw [hS.udpLayerEq]; exact hCnt⟩, ?_, ?_⟩
  · intro count hCount _ i sock hi hRead
    rw [hS.udpLayerEq] at hCount hRead
    obtain rfl := Library.ok_inj (hCnt.symm.trans hCount)
    exact hEmpty i sock hi hRead
  · intro hQuiet
    rw [hS.udpQuiet] at hQuiet
    cases hQuiet

/-- Unified initial socket-set invariant bundle from `SocketSet::new`,
`Tcp::new`, optional cookie key, `Tcp::set_device_mtu`, and `Udp::new`. -/
structure InitialSocketsFacts
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (tcpHost : fictionet_layer_tcp.Tcp TM B G C O)
    (udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr)
    (ss : Sockets) : Prop where
  tcpHostEq : ss.tcp.host = tcpHost
  udpLayerEq : ss.udp.udp = udpLayer
  quiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none
  reportsOwed : ss.tcp.host.reports_owed = false
  tcpDueRaw : ∀ tick : U64, TcpDueCacheRaw tcp ss.tcp tick
  tcpDueOk : ∀ tick : U64, TcpDueCacheOk tcp ss.tcp tick
  udpCount : ∃ n,
    udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      ss.udp.udp.rows = ok n
  udpNoNamed : UdpNoNamedEmpty udp ss.udp
  udpUnchosen : ss.udp.udp.chosen = core.num.Usize.MAX
  udpQuietOk : UdpQuietCacheOk udp ss
  tcpCountZero : ss.tcp.count = 0#usize
  udpCountZero : ss.udp.count = 0#usize
  tcpPendingFalse : ss.tcp.pending = false

/-- Project `PollSocketEntryInvariants` from `InitialSocketsFacts`. -/
theorem InitialSocketsFacts.toPollSocketEntryInvariants
    {tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {ss : Sockets}
    (h : InitialSocketsFacts tcp udp tcpHost udpLayer ss) :
    PollSocketEntryInvariants tcp udp ss :=
  ⟨h.quiet, fun tick _ => h.tcpDueOk tick, h.udpCount, h.udpNoNamed, h.udpUnchosen⟩

/-- Construct `InitialSocketsFacts` from `SocketSet::new`, `Tcp::new` (with
optional cookie key and device MTU), and `Udp::new`, using only `RowsLawful`. -/
theorem initial_sockets_of_new
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (hTRows : RowsLawful rowOps) (hURows : RowsLawful udpRowOps)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer))
    (hNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss)) :
    InitialSocketsFacts tcp udp tcpHost udpLayer ss := by
  have hS := socket_set_new_fields hNew
  have hT := tcp_new_initial_fields (tcp := tcp) hTRows startTcp installed onDevice
  have hU := socket_set_new_udp_entry_guards hURows startUdp hNew
  exact {
    tcpHostEq := hS.tcpHostEq
    udpLayerEq := hS.udpLayerEq
    quiet := ⟨by rw [hS.tcpHostEq]; exact hT.1, hU.1⟩
    reportsOwed := by rw [hS.tcpHostEq]; exact hT.2.1
    tcpDueRaw := socket_set_new_tcp_due_cache_raw hTRows startTcp installed onDevice hNew
    tcpDueOk := socket_set_new_tcp_due_cache_ok hTRows startTcp installed onDevice hNew
    udpCount := hU.2.2.1
    udpNoNamed := hU.2.2.2.1
    udpUnchosen := hU.2.1
    udpQuietOk := hU.2.2.2.2
    tcpCountZero := hS.tcpCount
    udpCountZero := hS.udpCount
    tcpPendingFalse := hS.tcpPending }

/-- Directly establish `PollSocketEntryInvariants` from construction. -/
theorem pollSocketEntryInvariants_of_new
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (hTRows : RowsLawful rowOps) (hURows : RowsLawful udpRowOps)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ deviceMtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpLayer))
    (hNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss)) :
    PollSocketEntryInvariants tcp udp ss :=
  (initial_sockets_of_new hTRows hURows startTcp installed onDevice startUdp hNew).toPollSocketEntryInvariants

/-- Initial `Related`, `RelatedByRows`, and `PollReach.start` for the joined
view of any newly constructed interface and socket set. -/
theorem initial_related_and_reach
    {Q A : Type} (api : Api Layers Q A)
    (ifaceState : iface.InterfaceOf R MB) (ss : Sockets) (control : Control) :
    let initial := joinedView ifaceState ss control
    Related ifaceState ss control initial ∧
    RelatedByRows rowOps ifaceState ss control initial ∧
    PollReach tcp udp api initial initial :=
  ⟨rfl, Related.byRows rfl, Reach.start⟩

#print axioms socket_set_new_fields
#print axioms tcp_new_initial_fields
#print axioms tcp_new_open_resolution_with_settle_start
#print axioms udp_new_rowsOk
#print axioms udp_new_initial_rows
#print axioms udp_new_initial_fields
#print axioms socket_set_new_tcp_due_cache_raw
#print axioms socket_set_new_tcp_due_cache_ok
#print axioms socket_set_new_udp_entry_guards
#print axioms InitialSocketsFacts.toPollSocketEntryInvariants
#print axioms initial_sockets_of_new
#print axioms pollSocketEntryInvariants_of_new
#print axioms initial_related_and_reach

/-- TCP's row count is read from the host alone. -/
theorem tcpSockets_rows_of_host {a b : sockets.tcp.TcpSockets TM TE B G C O} (host : b.host = a.host) :
    sockets.tcp.TcpSockets.rows tcp b = sockets.tcp.TcpSockets.rows tcp a := by
  unfold sockets.tcp.TcpSockets.rows
  rw [host]

end StackGlue.Poll
