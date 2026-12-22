import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeSetup
import StackProofs.Top.Glue.PollBuilderOrderInit
import UdpLayer.Top.InUse
import TcpLayer.Top.Calls.InUse
import StackProofs.Effect.Stack.SocketSetNew

/-! # Cold builder-order borrowed-slice `SocketSet` construction

Constructs the 2-row borrowed-slice `SocketSet` (`borrowTcpSocketsMemory`,
`borrowUdpSocketsMemory .Off`) in the actual cold builder order:
- `Tcp.new` without any preceding `Tcp.set_device_mtu` (`device_mtu = 0#u32`),
- `Udp.new` with cold `{ HostConfig.ZERO with ephemeral_key := udpKey }` and
  empty `UdpAddresses.NONE` (`source4 = 0`, `source6 = 0`, `size4_max = 0`,
  `size6_max = 0`, `addresses = NONE`),
- passed directly into `SocketSet.new` (`config_gen = 0#u64`,
  `payload4_max = Usize.MAX`, `payload6_max = Usize.MAX`),
for arbitrary `(id : U32)` and `(tcpKey udpKey : Std.Array U8 32#usize)`, and
instantiates `BuilderColdStart` via `builder_cold_start_borrowed`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section BorrowedColdStart

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private abbrev BorrowRow := Socket (Slice Meta) (Slice U8)
private abbrev bMetaRead := borrowUdpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bMetaWrite := borrowUdpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev bPayWrite := borrowUdpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem half_usize_max_spec_cold :
    ∃ half : Usize, (core.num.Usize.MAX / 2#usize : Result Usize) = ok half ∧ 3000 ≤ half.val := by
  obtain ⟨q, hq, hqv⟩ := StackDifftest.ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  refine ⟨q, hq, ?_⟩
  have hM : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX, Usize.max]
  have h6000 := usize_max_ge_6000
  rw [hqv, hM]
  change 3000 ≤ Usize.max / 2
  omega

private theorem cold_rows_len : concreteUdpArenas.rows.len = 2#usize := by
  apply UScalar.eq_of_val_eq
  simp [Slice.len, concreteUdpArenas, mkSlice_val]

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
(`config_gen = 0#u64`, `payload4_max = Usize.MAX`, `payload6_max = Usize.MAX`). -/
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
  udpPay4Max : ss.udp.payload4_max = core.num.Usize.MAX
  udpPay6Max : ss.udp.payload6_max = core.num.Usize.MAX

private theorem cold_udp_queues_fit :
    fictionet_layer_udp.memory.queues_fit
      bMetaRead bMetaWrite bPayRead bPayWrite
      borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst
      concreteUdpArenas.rows
      { rows := 2#usize, entries := 2#usize, payload_bytes := 1452#usize,
        entries_total := 8#usize, payload_total := 5808#usize } = ok true := by
  unfold fictionet_layer_udp.memory.queues_fit
  obtain ⟨half, hHalf, hHalfGe⟩ := half_usize_max_spec_cold
  have hCnt : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count
      concreteUdpArenas.rows = ok 2#usize := by
    simp [borrowUdpMem, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      cold_rows_len]
  rw [hHalf, Std.bind_ok, hCnt, Std.bind_ok]
  have hNot2Gt : ¬ ((2#usize : Usize) > half) := by
    intro h; have : (2#usize : Usize).val > half.val := h
    change 2 > half.val at this; omega
  have hNot1452Gt : ¬ ((1452#usize : Usize) > half) := by
    intro h; have : (1452#usize : Usize).val > half.val := h
    change 1452 > half.val at this; omega
  have h2 : fictionet_layer_udp.memory.queues_fit_loop
      bMetaRead bPayRead borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst
      concreteUdpArenas.rows
      { rows := 2#usize, entries := 2#usize, payload_bytes := 1452#usize,
        entries_total := 8#usize, payload_total := 5808#usize } half 2#usize 2#usize = ok true := by
    unfold fictionet_layer_udp.memory.queues_fit_loop; simp
  have hAsMeta : ∀ s, bMetaRead.as_ref s = ok s := fun _ => rfl
  have hAsPay : ∀ s, bPayRead.as_ref s = ok s := fun _ => rfl
  have hRowGet (i : Usize) (hi : i = 0#usize ∨ i = 1#usize) :
      borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row
        concreteUdpArenas.rows i = ok (some concreteEmptySocket) := by
    rcases hi with rfl | rfl <;>
    · simp only [borrowUdpMem, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
        core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok,
        slice_getElem?_eq_val, concreteUdpArenas, mkSlice_val]
      rfl
  have h1 : fictionet_layer_udp.memory.queues_fit_loop
      bMetaRead bPayRead borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst
      concreteUdpArenas.rows
      { rows := 2#usize, entries := 2#usize, payload_bytes := 1452#usize,
        entries_total := 8#usize, payload_total := 5808#usize } half 2#usize 1#usize = ok true := by
    unfold fictionet_layer_udp.memory.queues_fit_loop
    simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte,
      hRowGet 1#usize (Or.inr rfl), Std.bind_ok, concreteEmptySocket, concreteEmptyQueue,
      hAsMeta, hAsPay, concretePayloadSlice_len, concreteMetaSlice_len,
      show ¬ ((2#usize : Usize) < 2#usize) by decide,
      show ¬ ((1452#usize : Usize) < 1452#usize) by decide,
      hNot2Gt, hNot1452Gt, decide_false, Bool.false_or, Bool.false_eq_true,
      StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, h2]
  unfold fictionet_layer_udp.memory.queues_fit_loop
  simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte,
    hRowGet 0#usize (Or.inl rfl), Std.bind_ok, concreteEmptySocket, concreteEmptyQueue,
    hAsMeta, hAsPay, concretePayloadSlice_len, concreteMetaSlice_len,
    show ¬ ((2#usize : Usize) < 2#usize) by decide,
    show ¬ ((1452#usize : Usize) < 1452#usize) by decide,
    hNot2Gt, hNot1452Gt, decide_false, Bool.false_or, Bool.false_eq_true,
    StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, h1]

/-- Constructive witness of `StandardBorrowedSocketStartBeforeSync` for any
socket-set identifier `id` and arbitrary 32-byte TCP/UDP keys, with zero
preceding `Tcp.set_device_mtu` or staged UDP source. -/
theorem standard_borrowed_socket_start_before_sync
    (id : U32) (tcpKey udpKey : Std.Array U8 32#usize) :
    ∃ tcpHost udpState ss,
      StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss := by
  -- 1. Construct cold `Tcp.new` (`device_mtu = 0#u32`, `rows = Slice.new _`).
  have hTcpNew : ∃ tcpHost,
      fictionet_layer_tcp.Tcp.new borrowTcpMemory concreteTcpCfg concreteTcpArenas tcpKey =
        ok (some tcpHost) ∧
      tcpHost.rows = Slice.new _ ∧ tcpHost.device_mtu = 0#u32 ∧
      tcpHost.owed_len = 0#usize ∧ tcpHost.prepared = .Nothing ∧
      tcpHost.too_big = none ∧ tcpHost.reports_owed = false ∧
      tcpHost.advice_owed = false ∧ tcpHost.deferred_mask = 0#u8 := by
    have hSat0 : ∀ b, fictionet_layer_tcp.memory.sat_mul_usize 0#usize b = ok 0#usize := by
      intro b; unfold fictionet_layer_tcp.memory.sat_mul_usize; simp
    unfold fictionet_layer_tcp.Tcp.new fictionet_layer_tcp.memory.MAX_HALF
      fictionet_layer_tcp.memory.layout fictionet_layer_tcp.memory.buffers_fit
      fictionet_layer_tcp.memory.reset_rows
    simp only [concreteTcpCfg, concreteTcpArenas, borrowTcpMemory, layer.Places.Blanket,
      layer.Rows.Blanket, layer.Rows.Blanket.count,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref, core.convert.AsMutMut,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      Slice.Insts.CoreConvertAsMutSlice, lift, hSat0, Std.bind_ok]
    have hOwedLen : (mkSlice [concreteTcpOwed] (by decide)).len = 1#usize :=
      mkSlice_len [concreteTcpOwed] (by decide) 1#usize rfl
    have hRowsLen : (Slice.new (fictionet_layer_tcp.conn.Conn (Slice U8)
      (Slice fictionet_layer_tcp.assemble.Run))).len = 0#usize := by
      apply UScalar.eq_of_val_eq; rfl
    obtain ⟨halfMax, hMaxHalf, hHalfGe⟩ := half_usize_max_spec_cold
    rw [hMaxHalf, Std.bind_ok]
    have hNot0Gt : ¬ ((0#usize : Usize) > halfMax) := by
      intro h; have : (0#usize : Usize).val > halfMax.val := h
      change 0 > halfMax.val at this; omega
    have hNot1Gt : ¬ ((1#usize : Usize) > halfMax) := by
      intro h; have : (1#usize : Usize).val > halfMax.val := h
      change 1 > halfMax.val at this; omega
    have hBufLoop : fictionet_layer_tcp.memory.buffers_fit_loop
        (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice U8))
        (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice U8))
        (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice fictionet_layer_tcp.assemble.Run))
        (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice fictionet_layer_tcp.assemble.Run))
        (layer.Rows.Blanket (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _))
          (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)))
        (Slice.new _)
        { rows := 0#usize, receive_bytes := 0#usize, send_bytes := 0#usize, buffer_bytes := 0#usize,
          runs := 0#usize, early := 0#usize, run_places := 0#usize, owed := 1#usize }
        0#usize 0#usize = ok true := by
      unfold fictionet_layer_tcp.memory.buffers_fit_loop; simp
    have hResetLoop : fictionet_layer_tcp.memory.reset_rows_loop
        (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice U8))
        (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice U8))
        (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice fictionet_layer_tcp.assemble.Run))
        (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice fictionet_layer_tcp.assemble.Run))
        (layer.Rows.Blanket (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _))
          (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)))
        (Slice.new _) 0#usize 0#usize = ok (Slice.new _) := by
      unfold fictionet_layer_tcp.memory.reset_rows_loop; simp
    simp only [hRowsLen, hOwedLen, hNot0Gt, hNot1Gt,
      show ¬ ((0#usize : Usize) < 0#usize) by decide,
      show ¬ ((1#usize : Usize) < 1#usize) by decide,
      show ¬ ((1#usize : Usize) = 0#usize) by decide,
      ↓reduceIte, hBufLoop, hResetLoop, Std.bind_ok]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tcpHost, hTcpNew, hTcpRows, hTcpMtu, hTcpOwed, hTcpPrep, hTcpTooBig,
    hTcpRep, hTcpAdv, hTcpDef⟩ := hTcpNew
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
    unfold fictionet_layer_udp.Udp.new
    have hMin : fictionet_layer_udp.MIN_RECEIVE_BUFFER = 1452#usize := by
      unfold fictionet_layer_udp.MIN_RECEIVE_BUFFER; rfl
    have hMul1 : (2#usize : Usize) * 2#usize = ok 4#usize := by
      obtain ⟨x, hx, hxv⟩ := StackDifftest.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 2#usize)
        (by have := usize_max_ge_6000; scalar_tac))
      rwa [show x = 4#usize from UScalar.eq_of_val_eq hxv] at hx
    have hMul2 : (4#usize : Usize) * 2#usize = ok 8#usize := by
      obtain ⟨x, hx, hxv⟩ := StackDifftest.ok_of_spec (Usize.mul_spec (x := 4#usize) (y := 2#usize)
        (by have := usize_max_ge_6000; scalar_tac))
      rwa [show x = 8#usize from UScalar.eq_of_val_eq hxv] at hx
    have hMul3 : (4#usize : Usize) * 1452#usize = ok 5808#usize := by
      obtain ⟨x, hx, hxv⟩ := StackDifftest.ok_of_spec (Usize.mul_spec (x := 4#usize) (y := 1452#usize)
        (by have := usize_max_ge_6000; scalar_tac))
      rwa [show x = 5808#usize from UScalar.eq_of_val_eq hxv] at hx
    have hLayoutUdp : fictionet_layer_udp.memory.layout concreteUdpCfg =
        ok { rows := 2#usize, entries := 2#usize, payload_bytes := 1452#usize,
             entries_total := 8#usize, payload_total := 5808#usize } := by
      unfold fictionet_layer_udp.memory.layout
      simp only [concreteUdpCfg, hMul1, hMul2, hMul3, Std.bind_ok]
    have hReadsNone : UdpEffect.ReadsAs borrowUdpMem.AddressListInst
        fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
        (addressListsOf fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE) :=
      ⟨rfl, rfl, rfl⟩
    have hG4 : fictionet_layer_udp.group4 0#u32 = ok false := by rw [UdpEffect.group4_eq]; rfl
    have hG6 : fictionet_layer_udp.group6 0#u128 = ok false := by rw [UdpEffect.group6_eq]; rfl
    have hAnyG : fictionet_layer_udp.any_group borrowUdpMem.AddressListInst
        fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE = ok false := by
      rw [UdpEffect.any_group_eq hReadsNone]
      unfold UdpEffect.anyGroupOf addressListsOf
        fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
      simp [Array.val_to_slice, Array.repeat_val, UdpEffect.isGroup4, UdpEffect.isGroup6]
      decide
    have hAnyIp : borrowUdpMem.AddressListInst.any_ip
        fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE = ok false := by
      unfold borrowUdpMem borrowUdpMemory
        fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
      rfl
    have hRowsCnt : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count
        concreteUdpArenas.rows = ok 2#usize := by
      simp [borrowUdpMem, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
        core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        cold_rows_len]
    have hNewLoop : fictionet_layer_udp.Udp.new_loop borrowUdpMem 2#usize
        concreteUdpArenas.rows 0#usize = ok concreteUdpArenas.rows := by
      have hCloseId : Socket.close bMetaRead bMetaWrite bPayRead bPayWrite
          concreteEmptySocket = ok concreteEmptySocket := by
        unfold Socket.close Queue.clear; simp [concreteEmptySocket, concreteEmptyQueue]
      have hClrTx : Queue.clear bMetaRead bMetaWrite bPayRead bPayWrite
          concreteEmptySocket.tx = ok concreteEmptyQueue := rfl
      have hSockRec :
          ({ concreteEmptySocket with
              deferred := false, wait_v6 := .None, tx := concreteEmptyQueue } : BorrowRow) =
            concreteEmptySocket := rfl
      have hMut (i : Usize) (hi : i = 0#usize ∨ i = 1#usize) :
          borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut
            concreteUdpArenas.rows i =
          ok (some concreteEmptySocket, fun o => concreteUdpArenas.rows.set_opt i o) ∧
          concreteUdpArenas.rows.set_opt i (some concreteEmptySocket) = concreteUdpArenas.rows := by
        rcases hi with rfl | rfl <;>
        · refine ⟨?_, ?_⟩
          · simp only [borrowUdpMem, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row_mut,
              core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
              Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
              core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair,
              slice_getElem?_eq_val, concreteUdpArenas, mkSlice_val]
            rfl
          · apply Slice.ext
            simp [concreteUdpArenas, Slice.set_opt_val_eq, list_set_opt_some, mkSlice_val]
      have h2 : Udp.new_loop borrowUdpMem 2#usize concreteUdpArenas.rows 2#usize =
          ok concreteUdpArenas.rows := by unfold Udp.new_loop; simp
      have h1 : Udp.new_loop borrowUdpMem 2#usize concreteUdpArenas.rows 1#usize =
          ok concreteUdpArenas.rows := by
        unfold Udp.new_loop
        simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte,
          (hMut 1#usize (Or.inr rfl)).1, (hMut 1#usize (Or.inr rfl)).2,
          Std.bind_ok, uncurry_apply_pair, hCloseId, hClrTx, hSockRec,
          StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, h2]
      unfold Udp.new_loop
      simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte,
        (hMut 0#usize (Or.inl rfl)).1, (hMut 0#usize (Or.inl rfl)).2,
        Std.bind_ok, uncurry_apply_pair, hCloseId, hClrTx, hSockRec,
        StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, h1]
    have hSrc4 : fictionet_layer_udp.source4_of borrowUdpMem.AddressListInst 0#u32
        fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE = ok 0#u32 :=
      borrow_source4_of_zeros
    have hBoot : fictionet_layer_udp.BootstrapMode.configured borrowUdpMem =
        ok { mode := .Off, memory := () } := by
      unfold fictionet_layer_udp.BootstrapMode.configured borrowUdpMem borrowUdpMemory
      simp [Std.bind_ok]
    rw [hLayoutUdp]
    simp only [concreteUdpCfg, coldBorrowedUdpHost, coldBorrowedUdpArenas,
      fictionet_layer_udp.memory.HostConfig.ZERO, hMin,
      show ¬ ((2#usize : Usize) = 0#usize) by decide,
      show ¬ ((1452#usize : Usize) < 1452#usize) by decide,
      show ¬ ((2#usize : Usize) < 2#usize) by decide,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hG4, hG6, hAnyG, hAnyIp, Bool.and_false, Std.bind_ok,
      hRowsCnt, cold_udp_queues_fit, hNewLoop, hSrc4, hBoot]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
      simp [borrowUdpMem, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
        core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        cold_rows_len]
    let t : sockets.tcp.TcpSockets _ _ _ _ _ _ :=
      { set := id, host := tcpHost, entries := Slice.new sockets.TcpEntry, count := 0#usize,
        receive_bytes := concreteCapacities.tcp_receive, send_bytes := concreteCapacities.tcp_send,
        now := 0#u64, due_at := core.num.U64.MAX, input := false, touched := false, called := false,
        reported := false, pending := false, epoch := 0#u64, room_given := false }
    let u : sockets.udp.UdpSockets _ _ _ _ _ _ :=
      { set := id, udp := udpState, entries := concreteUdpEntries, count := 0#usize,
        queue_entries := concreteCapacities.udp_entries, queue_bytes := concreteCapacities.udp_payload,
        payload4_max := core.num.Usize.MAX, payload6_max := core.num.Usize.MAX }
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
      rowsU, hR2, hTcpFree, hUdpFree, rfl⟩, rfl, rfl, rfl⟩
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
    by rw [hF.udpLayerEq]; exact hUdpAddrs,
    hF.udpPayload4Max, hF.udpPayload6Max⟩

/-- Instantiate `BuilderColdStart` and cold builder invariants/relations from
`StandardBorrowedSocketStartBeforeSync` and any `InterfaceOf.new` witness. -/
theorem StandardBorrowedSocketStartBeforeSync.toBuilderColdStart
    {R MB : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant}
    {id : U32} {tcpKey udpKey : Std.Array U8 32#usize}
    {tcpHost : AppBorrowTcpHost} {udpState : AppBorrowUdpState}
    {s : iface.InterfaceOf R MB} {ss : AppBorrowSockets}
    (start : StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now =
      ok (some s, dev')) :
    BuilderColdStart driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      address linkSources ports dev dev' now id concreteTcpCfg concreteTcpArenas tcpKey none
      tcpHost tcpHost (Slice.new _) concreteUdpCfg (coldBorrowedUdpHost udpKey)
      coldBorrowedUdpArenas udpState concreteUdpEntries concreteCapacities s ss ∧
    ss.tcp.host.device_mtu = 0#u32 ∧
    ss.config_gen = 0#u64 ∧
    facade.needs_config_sync ss.config_gen s.stack.config_gen = ok true ∧
    TcpLayerTopJoin.OpenResolutionRelWithSettle borrowTcpMemory borrowTcpStorageLaws
      concreteTcpCfg tcpKey none 0#u32 ss.tcp.host [] [] ∧
    TcpEventMtuOpenRel borrowTcpMemory borrowTcpStorageLaws concreteTcpCfg tcpKey none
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
