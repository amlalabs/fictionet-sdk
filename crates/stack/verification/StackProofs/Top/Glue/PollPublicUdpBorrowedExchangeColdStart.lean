import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeSetup
import StackProofs.Top.Glue.PollBuilderOrderInit
import UdpLayer.Top.InUse
import TcpLayer.Top.Calls.Sizes
import StackProofs.Top.Glue.PollRowsReadInjectiveVec
import UdpLayer.Top.NewOnClosed
import TcpLayer.Top.Calls.InUse
import StackProofs.Effect.Stack.SocketSetNew

/-! # Cold builder-order borrowed-slice `SocketSet` construction

Constructs the 2-row borrowed-slice `SocketSet` (`borrowTcpSocketsMemory`,
`borrowUdpSocketsMemory .Off`) in the actual cold builder order:
- `Tcp.new` without any preceding `Tcp.set_device_mtu` (`device_mtu = 0#u32`),
- `Udp.new` with cold `{ HostConfig.ZERO with ephemeral_key := udpKey }` and
  empty `UdpAddresses.NONE` (`source4 = 0`, `source6 = 0`, `size4_max = 0`,
  `size6_max = 0`, `addresses = NONE`),
- passed directly into `SocketSet.new` (`config_gen = 0#u64`),
for arbitrary `(id : U32)` and `(tcpKey udpKey : Std.Array U8 32#usize)`, and
instantiates `BuilderColdStart` via `builder_cold_start_borrowed`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section BorrowedColdStart

private abbrev borrowUdpMem := borrowUdpMemory .Off

private theorem cold_entries_length : concreteUdpEntries.length = 2 := by
  simp [Slice.length, concreteUdpEntries, mkSlice_val]

private theorem cold_entries_len : concreteUdpEntries.len = 2#usize := by
  apply UScalar.eq_of_val_eq
  simpa [Slice.len, Slice.length] using cold_entries_length

/-- Cold UDP host configuration before any `InterfaceOf.poll`: zero sources and
zero maximum sizes, carrying an arbitrary ephemeral key. -/
def coldBorrowedUdpHost (udpKey : Std.Array U8 32#usize) : fictionet_layer_udp.memory.HostConfig :=
  { fictionet_layer_udp.memory.HostConfig.ZERO with ephemeral_key := udpKey }

/-- Cold 2-row borrowed UDP arenas with empty `UdpAddresses.NONE`. -/
def coldBorrowedUdpArenas : AppBorrowUdpArenas :=
  { rows := concreteUdpArenas.rows
    addresses := fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE }

/-- Exact field readbacks of the cold builder-order borrowed-slice `SocketSet`:
`Tcp.new` (with `device_mtu = 0#u32`, no `Tcp.set_device_mtu`), `Udp.new` (with
`HostConfig.ZERO` + `udpKey` and `UdpAddresses.NONE`), and `SocketSet.new`
(`config_gen = 0#u64`). -/
structure StandardBorrowedSocketStartBeforeSync
    (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (tcpHost : AppBorrowTcpHost) (udpState : AppBorrowUdpState)
    (ss : AppBorrowSockets) : Prop where
  tcpNew : fictionet_layer_tcp.Tcp.new borrowTcpMemory concreteTcpCfg concreteTcpArenas tcpKey =
    ok (some tcpHost)
  udpNew : fictionet_layer_udp.Udp.new (borrowUdpMemory .Off) concreteUdpCfg
    (coldBorrowedUdpHost udpKey) coldBorrowedUdpArenas = ok (some udpState)
  sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) id
    (tcpHost, Slice.new _) (udpState, concreteUdpEntries) concreteCapacities = ok (.Ok ss)
  configGen : ss.config_gen = 0#u64
  arrivedChanged : ss.arrived_changed = false
  udpQuiet : ss.udp_quiet = false
  tcpSet : ss.tcp.set = id
  tcpCount : ss.tcp.count = 0#usize
  tcpRows : ss.tcp.host.rows = Slice.new _
  tcpMtu : ss.tcp.host.device_mtu = 0#u32
  tcpOwedLen : ss.tcp.host.owed_len = 0#usize
  tcpPrepared : ss.tcp.host.prepared = .Nothing
  tcpTooBig : ss.tcp.host.too_big = none
  tcpReportsOwed : ss.tcp.host.reports_owed = false
  tcpAdviceOwed : ss.tcp.host.advice_owed = false
  tcpDeferredMask : ss.tcp.host.deferred_mask = 0#u8
  tcpDueAt : ss.tcp.due_at = core.num.U64.MAX
  tcpPending : ss.tcp.pending = false
  tcpInput : ss.tcp.input = false
  tcpTouched : ss.tcp.touched = false
  tcpCalled : ss.tcp.called = false
  tcpReported : ss.tcp.reported = false
  tcpRoomGiven : ss.tcp.room_given = false
  udpSet : ss.udp.set = id
  udpCount : ss.udp.count = 0#usize
  udpEntries : ss.udp.entries = concreteUdpEntries
  udpRows : ss.udp.udp.rows = concreteUdpArenas.rows
  udpTurn : ss.udp.udp.turn = 0#usize
  udpChosen : ss.udp.udp.chosen = core.num.Usize.MAX
  udpSendErr : ss.udp.udp.send_error = none
  udpTooBig : ss.udp.udp.too_big = none
  udpBootstrap : ss.udp.udp.bootstrap = { mode := .Off, memory := () }
  udpDeferredAt : ss.udp.udp.deferred_at = core.num.U64.MAX
  udpSource4 : ss.udp.udp.source4 = 0#u32
  udpSource6 : ss.udp.udp.source6 = 0#u128
  udpSize4Max : ss.udp.udp.size4_max = 0#usize
  udpSize6Max : ss.udp.udp.size6_max = 0#usize
  udpAddresses : ss.udp.udp.addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE

/-- Constructive witness of `StandardBorrowedSocketStartBeforeSync` for any
socket-set identifier `id` and arbitrary 32-byte TCP/UDP keys, with zero
preceding `Tcp.set_device_mtu` or staged UDP source. -/
theorem standard_borrowed_socket_start_before_sync
    (id : U32) (tcpKey udpKey : Std.Array U8 32#usize) :
    ∃ tcpHost udpState ss,
      StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss := by
  -- 1. Construct cold `Tcp.new` (`device_mtu = 0#u32`, `rows = Slice.new _`).
  obtain ⟨tcpHost, hTcpNew, hTcpRows, hTcpMtu, hTcpOwed, hTcpPrep, hTcpTooBig,
    hTcpRep, hTcpAdv, hTcpDef⟩ := concrete_tcp_new tcpKey
  -- 2. Construct cold `Udp.new` (`source4 = 0`, `source6 = 0`, `size4_max = 0`, `size6_max = 0`, `NONE`).
  have hUdpNew : ∃ udpState,
      fictionet_layer_udp.Udp.new (borrowUdpMemory .Off) concreteUdpCfg
        (coldBorrowedUdpHost udpKey) coldBorrowedUdpArenas = ok (some udpState) ∧
      udpState.rows = concreteUdpArenas.rows ∧ udpState.turn = 0#usize ∧
      udpState.chosen = core.num.Usize.MAX ∧ udpState.send_error = none ∧
      udpState.too_big = none ∧ udpState.bootstrap = { mode := .Off, memory := () } ∧
      udpState.deferred_at = core.num.U64.MAX ∧ udpState.source4 = 0#u32 ∧
      udpState.source6 = 0#u128 ∧ udpState.size4_max = 0#usize ∧
      udpState.size6_max = 0#usize ∧
      udpState.addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE := by
    have most := usize_max_ge_6000
    have run := UdpLayerTop.udp_new_unaddressed (mem := borrowUdpMem) rfl (borrowUdpStorageLaws .Off).rows
      (sliceRows_injective _) rfl concreteUdpCfg udpKey (by decide) (by decide)
      (show 2 * 2 * 2 < Usize.max by omega) (show 2 * 2 * 1452 < Usize.max by omega) concrete_udp_rows_count
      fun i inside => ⟨_, _, _, _, _, concrete_udp_row i inside, concrete_udp_socket_fits⟩
    exact ⟨_, run, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨udpState, hUdpNew, hUdpRows, hUdpTurn, hUdpChosen, hUdpSendErr, hUdpTooBig,
    hUdpBoot, hUdpDef, hUdpSrc4, hUdpSrc6, hUdpS4, hUdpS6, hUdpAddrs⟩ := hUdpNew
  -- 3. Construct `SocketSet.new` directly from cold `(tcpHost, udpState)`.
  have hSockNew : ∃ ss,
      sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) id
        (tcpHost, Slice.new _) (udpState, concreteUdpEntries) concreteCapacities = ok (.Ok ss) ∧
      ss.tcp.set = id ∧ ss.udp.set = id ∧ ss.udp.entries = concreteUdpEntries := by
    have hTcpFree : fictionet_layer_tcp.stream.Tcp.in_use borrowTcpMemory tcpHost = ok false :=
      TcpLayerTopStart.tcp_new_not_in_use borrowTcpMemory borrowTcpStorageLaws.rows hTcpNew
    have hUdpFree : fictionet_layer_udp.Udp.in_use borrowUdpMem udpState = ok false :=
      UdpLayerTop.udp_new_not_in_use (borrowUdpMemory .Off) (borrowUdpStorageLaws .Off).rows hUdpNew
    have hTcpRows0 : borrowTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
        tcpHost.rows = ok 0#usize := by
      rw [hTcpRows]
      simp only [borrowTcpMemory, layer.Places.Blanket, layer.Rows.Blanket, layer.Rows.Blanket.count,
        core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok]
      congr 1
    have hUdpRows2 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count
        udpState.rows = ok 2#usize := by
      rw [hUdpRows]
      exact concrete_udp_rows_count
    let t : sockets.tcp.TcpSockets _ _ _ _ _ _ :=
      { set := id, host := tcpHost, entries := Slice.new sockets.TcpEntry, count := 0#usize,
        receive_bytes := concreteCapacities.tcp_receive, send_bytes := concreteCapacities.tcp_send,
        now := 0#u64, due_at := core.num.U64.MAX, input := false, touched := false, called := false,
        reported := false, pending := false, epoch := 0#u64, room_given := false }
    let u : sockets.udp.UdpSockets _ _ _ _ _ _ :=
      { set := id, udp := udpState, entries := concreteUdpEntries, count := 0#usize,
        queue_entries := concreteCapacities.udp_entries, queue_bytes := concreteCapacities.udp_payload }
    have hTcpEntLen : (Slice.new sockets.TcpEntry).len = 0#usize := by
      apply UScalar.eq_of_val_eq; rfl
    have hTcpMatch : sockets.tcp.TcpSockets.entries_match_loop 0#usize (Slice.new sockets.TcpEntry) 0#usize =
        ok (Slice.new sockets.TcpEntry) := by
      unfold sockets.tcp.TcpSockets.entries_match_loop; simp
    have hUdpMatch : sockets.udp.UdpSockets.entries_match_loop 2#usize concreteUdpEntries 0#usize =
        ok concreteUdpEntries := by
      have h2 : sockets.udp.UdpSockets.entries_match_loop 2#usize concreteUdpEntries 2#usize =
          ok concreteUdpEntries := by
        unfold sockets.udp.UdpSockets.entries_match_loop; simp
      have hUpd1 : Slice.update concreteUdpEntries 1#usize sockets.UdpEntry.EMPTY =
          ok concreteUdpEntries := by
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec
          (Slice.update_spec concreteUdpEntries 1#usize sockets.UdpEntry.EMPTY
            (by rw [cold_entries_length]; decide))
        rw [hx, hxv]; congr 1
      have hUpd0 : Slice.update concreteUdpEntries 0#usize sockets.UdpEntry.EMPTY =
          ok concreteUdpEntries := by
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec
          (Slice.update_spec concreteUdpEntries 0#usize sockets.UdpEntry.EMPTY
            (by rw [cold_entries_length]; decide))
        rw [hx, hxv]; congr 1
      have h1 : sockets.udp.UdpSockets.entries_match_loop 2#usize concreteUdpEntries 1#usize =
          ok concreteUdpEntries := by
        unfold sockets.udp.UdpSockets.entries_match_loop
        simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte,
          hUpd1, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok, h2]
      unfold sockets.udp.UdpSockets.entries_match_loop
      simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte,
        hUpd0, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok, h1]
    have hCastMax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 2 ^ 32 - 1 := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt usize_max_ge_u32_max]; rfl
    have hR0 : sockets.row_u32 0#usize = ok (some 0#u32) := by
      unfold sockets.row_u32; simp only [lift, Std.bind_ok]
      have hNG : ¬ ((0#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX) := by
        intro h; have : (0#usize : Usize).val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val := h
        rw [hCastMax] at this; change 0 > 2 ^ 32 - 1 at this; omega
      simp only [hNG, ↓reduceIte]
      congr 2; apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl
    have hR2 : sockets.row_u32 2#usize = ok (some 2#u32) := by
      unfold sockets.row_u32; simp only [lift, Std.bind_ok]
      have hNG : ¬ ((2#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX) := by
        intro h; have : (2#usize : Usize).val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val := h
        rw [hCastMax] at this; change 2 > 2 ^ 32 - 1 at this; omega
      simp only [hNG, ↓reduceIte]
      congr 2; apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; rfl
    have rowsT : sockets.tcp.TcpSockets.rows borrowTcpSocketsMemory t = ok 0#usize := by
      unfold sockets.tcp.TcpSockets.rows fictionet_layer_tcp.Tcp.memory
      rw [Std.bind_ok]
      exact hTcpRows0
    have rowsU : sockets.udp.UdpSockets.rows (borrowUdpSocketsMemory .Off) u = ok 2#usize := hUdpRows2
    have matchT : sockets.tcp.TcpSockets.entries_match borrowTcpSocketsMemory t = ok (true, t) := by
      unfold sockets.tcp.TcpSockets.entries_match
      rw [rowsT, Std.bind_ok]
      simp only [t, borrowTcpSocketsMemory, core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
        Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut, Std.bind_ok,
        uncurry_apply_pair, hTcpEntLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hTcpMatch]
    have matchU : sockets.udp.UdpSockets.entries_match (borrowUdpSocketsMemory .Off) u = ok (true, u) := by
      unfold sockets.udp.UdpSockets.entries_match
      rw [rowsU, Std.bind_ok]
      simp only [u, borrowUdpSocketsMemory, core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
        Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut, Std.bind_ok,
        uncurry_apply_pair, cold_entries_len, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hUdpMatch]
    exact ⟨_, StackEffect.socketSet_new_ok_iff.mpr ⟨t, u, t, u, _, _, _, _, rfl, rfl, matchT, matchU, rowsT, hR0,
      rowsU, hR2, hTcpFree, hUdpFree,
      ⟨_, _, TcpTop.new_buffer_sizes hTcpNew, UdpLayerSim.udp_new_tells_config hUdpNew, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨ss, hSockNew, hTcpSet, hUdpSet, hUdpEnt⟩ := hSockNew
  have hF := socket_set_new_fields hSockNew
  refine ⟨tcpHost, udpState, ss, hTcpNew, hUdpNew, hSockNew,
    hF.configGen, hF.arrivedChanged, hF.udpQuiet,
    hTcpSet, hF.tcpCount,
    by rw [hF.tcpHostEq]; exact hTcpRows,
    by rw [hF.tcpHostEq]; exact hTcpMtu,
    by rw [hF.tcpHostEq]; exact hTcpOwed,
    by rw [hF.tcpHostEq]; exact hTcpPrep,
    by rw [hF.tcpHostEq]; exact hTcpTooBig,
    by rw [hF.tcpHostEq]; exact hTcpRep,
    by rw [hF.tcpHostEq]; exact hTcpAdv,
    by rw [hF.tcpHostEq]; exact hTcpDef,
    hF.tcpDueAt, hF.tcpPending, hF.tcpInput, hF.tcpTouched, hF.tcpCalled, hF.tcpReported,
    hF.tcpRoomGiven,
    hUdpSet, hF.udpCount, hUdpEnt,
    by rw [hF.udpLayerEq]; exact hUdpRows,
    by rw [hF.udpLayerEq]; exact hUdpTurn,
    by rw [hF.udpLayerEq]; exact hUdpChosen,
    by rw [hF.udpLayerEq]; exact hUdpSendErr,
    by rw [hF.udpLayerEq]; exact hUdpTooBig,
    by rw [hF.udpLayerEq]; exact hUdpBoot,
    by rw [hF.udpLayerEq]; exact hUdpDef,
    by rw [hF.udpLayerEq]; exact hUdpSrc4,
    by rw [hF.udpLayerEq]; exact hUdpSrc6,
    by rw [hF.udpLayerEq]; exact hUdpS4,
    by rw [hF.udpLayerEq]; exact hUdpS6,
    by rw [hF.udpLayerEq]; exact hUdpAddrs⟩

/-- Instantiate `BuilderColdStart` and cold builder invariants/relations from
`StandardBorrowedSocketStartBeforeSync` and any `InterfaceOf.new` witness. -/
theorem StandardBorrowedSocketStartBeforeSync.toBuilderColdStart
    {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant}
    {id : U32} {tcpKey udpKey : Std.Array U8 32#usize}
    {tcpHost : AppBorrowTcpHost} {udpState : AppBorrowUdpState}
    {s : iface.InterfaceOf R MB} {ss : AppBorrowSockets}
    (start : StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now =
      ok (some s, dev')) :
    BuilderColdStart driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      address linkSources ports ipv4Ids dev dev' now id concreteTcpCfg concreteTcpArenas tcpKey none
      tcpHost tcpHost (Slice.new _) concreteUdpCfg (coldBorrowedUdpHost udpKey)
      coldBorrowedUdpArenas udpState concreteUdpEntries concreteCapacities s ss ∧
    ss.tcp.host.device_mtu = 0#u32 ∧
    ss.config_gen = 0#u64 ∧
    facade.needs_config_sync ss.config_gen s.stack.config_gen = ok true ∧
    TcpLayerTopJoin.OpenResolutionRelWithSettle borrowTcpMemory borrowTcpStorageLaws
      concreteTcpCfg tcpKey none 0#u32 ss.tcp.host [] [] ∧
    TcpDeviceMtu.TcpEventMtuOpenRel borrowTcpMemory borrowTcpStorageLaws concreteTcpCfg tcpKey none
      0#u32 ss.tcp.host [] [] ∧
    ∃ (c : UdpLayerSim.Cfg) (facts : Udp.Host.Facts) (n : Usize),
      UdpLayerTop.LayerFactsOf c facts ∧
      UdpConfiguredStableRel (borrowUdpMemory .Off) c facts n ss.udp.udp [] [] :=
  builder_cold_start_borrowed .Off (cookieKey := none) ifaceNew start.tcpNew rfl start.udpNew
    (by unfold coldBorrowedUdpHost fictionet_layer_udp.memory.HostConfig.ZERO; rfl)
    (by unfold coldBorrowedUdpHost fictionet_layer_udp.memory.HostConfig.ZERO; rfl)
    (by unfold coldBorrowedUdpHost fictionet_layer_udp.memory.HostConfig.ZERO; rfl)
    (by unfold coldBorrowedUdpHost fictionet_layer_udp.memory.HostConfig.ZERO; rfl)
    rfl start.sockNew

end BorrowedColdStart

#print axioms standard_borrowed_socket_start_before_sync
#print axioms StandardBorrowedSocketStartBeforeSync.toBuilderColdStart

end StackGlue.Poll
