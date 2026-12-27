import StackProofs.Effect.Sockets.TcpConsume
import StackProofs.Effect.Sockets.TcpPeekSlice
import StackProofs.Effect.Sockets.TcpReadInto
import StackProofs.Top.Glue.PollTcpRowReads
import StackProofs.Top.Glue.PollPublicTcpPeekConsume
import StackProofs.Top.Glue.PollPublicTcpReadySend
import StackProofs.Top.Glue.PollPublicNetListenerHandles
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Effect.Flight.Clear
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_drop_room
import FictionetStack.Groups.sockets_tcp_TcpSockets_name_at
import FictionetStack.Groups.sockets_tcp_TcpSockets_release
import StackProofs.Effect.Sockets.Close
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_close
import FictionetStack.Groups.sockets_SocketSet_release_tcp

/-! # Native TCP application call and refusal bridge lemmas

Proves general native specifications over `FictionetStack` and
`FictionetLayerTcp` calls used by constructive TCP echo/close/reuse traces:
`recv_slice` (empty & single-run clear), `close` (`Established` & `CloseWait`),
`release_tcp` (queued-FIN `CloseWait` → `Use.Leaving`, immediate stale
rejection), `Tcp.settle` (`Closed` row reset), and `InvalidHandle` refusals on
`recv_slice`, `send_slice`, `peek_slice`, `consume`, `close`, `release_tcp`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open fictionet_interface_streams.tcp
open Machines Machines.Storage TcpLayerTopInv TcpLayerTopDataRing
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace StackGlue.Poll

section TcpApplicationOps

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "BRef" => tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "BMut" => tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "ERef" => tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
local notation "EMut" => tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst

/-! ### Stale-handle refusals across all TCP application calls -/

theorem tcpSockets_recv_slice_invalid_handle {ts : TcpSocks} {h : sockets.TcpHandle} {out : Slice U8}
    (hRow : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
    sockets.tcp_data.TcpSockets.recv_slice tcp ts h out = ok (.Err .InvalidHandle, ts, out) := by
  unfold sockets.tcp_data.TcpSockets.recv_slice; rw [hRow, Std.bind_ok]

theorem tcpSockets_send_slice_invalid_handle {ts : TcpSocks} {h : sockets.TcpHandle} {data : Slice U8}
    (hRow : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
    sockets.tcp_data.TcpSockets.send_slice tcp ts h data = ok (.Err .InvalidHandle, ts) := by
  unfold sockets.tcp_data.TcpSockets.send_slice; rw [hRow, Std.bind_ok]

theorem tcpSockets_peek_slice_invalid_handle {ts : TcpSocks} {h : sockets.TcpHandle} {out : Slice U8}
    (hRow : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
    sockets.tcp_data.TcpSockets.peek_slice tcp ts h out = ok (.Err .InvalidHandle, ts, out) :=
  StackEffect.tcpSockets_peek_slice_effect.mpr (.badHandle hRow)

theorem tcpSockets_consume_invalid_handle {ts : TcpSocks} {h : sockets.TcpHandle} {n : Usize}
    (hRow : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
    sockets.tcp_data.TcpSockets.consume tcp ts h n = ok (.Err .InvalidHandle, ts) :=
  StackEffect.tcpSockets_consume_effect.mpr (.badHandle hRow)

theorem tcpSockets_close_invalid_handle {ts : TcpSocks} {h : sockets.TcpHandle}
    (hRow : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
    sockets.tcp_calls.TcpSockets.close tcp ts h = ok (.Err .InvalidHandle, ts) :=
  StackEffect.close_of_run (.stale hRow)

theorem socketSet_release_tcp_invalid_handle {ss : Socks} {h : sockets.TcpHandle}
    (hRow : sockets.tcp.TcpSockets.row_of tcp ss.tcp h = ok (.Err ())) :
    sockets.SocketSet.release_tcp tcp udp ss h = ok (.Err (), ss) := by
  unfold sockets.SocketSet.release_tcp; rw [hRow, Std.bind_ok]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-! ### `TcpSockets.recv_slice`: empty read and ready single-run exact prefix read -/

private theorem stream_copy_prefix_fitting {src dst : Slice U8}
    (positive : 0 < src.length) (fits : src.length ≤ dst.length) :
    ∃ out,
      stream.copy_prefix dst src = ok (src.len, out) ∧
      out.val = src.val ++ dst.val.drop src.length ∧ out.length = dst.length := by
  have hChoose : (if src.len < dst.len then ok src.len else ok dst.len) = ok src.len := by
    split
    · rfl
    · rename_i h
      congr 1
      apply UScalar.eq_of_val_eq
      change ¬ src.length < dst.length at h
      change dst.length = src.length
      omega
  have hPos : src.len > 0#usize := by change 0 < src.length; exact positive
  obtain ⟨⟨dstPrefix, back⟩, hDst, _, dstLen, hBack⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := src.len } : core.ops.range.RangeTo Usize) dst fits)
  obtain ⟨srcPrefix, hSrc, hSrcVal⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ({ «end» := src.len } : core.ops.range.RangeTo Usize) src (by simp))
  have eqSrc : srcPrefix = src := by
    apply Slice.ext; rw [hSrcVal.1]; simp [List.slice]
  subst srcPrefix
  obtain ⟨copied, hCopy, copyEq⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 dstPrefix src dstLen)
  rw [copyEq] at hCopy
  refine ⟨back src, ?_, ?_, ?_⟩
  · unfold stream.copy_prefix
    dsimp only
    rw [hChoose, Std.bind_ok, ite_eq_left hPos, Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
      hDst, Std.bind_ok, Std.uncurry_apply_pair, Slice.index_SliceIndexRangeToUsizeSliceInst,
      hSrc, Std.bind_ok, hCopy, Std.bind_ok]
  · rw [hBack]
    simp [List.setSlice!, Slice.length, min_eq_left (show src.val.length ≤ dst.val.length from fits)]
  · change (back src).val.length = dst.val.length
    rw [hBack]
    simp [List.setSlice!, List.length_drop]

theorem tcpSockets_recv_slice_empty_established
    {ts : TcpSocks} {handle : sockets.TcpHandle} {at_ : Usize}
    {row : conn.Conn B G} {out : Slice U8}
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok at_))
    (rowRead : layer.Rows.row TcpRows ts.host.rows at_ = ok (some row))
    (hEst : row.incarnation.state = .Established)
    (hEmpty : row.recv_buffer.len = 0#usize) :
    sockets.tcp_data.TcpSockets.recv_slice tcp ts handle out = ok (.Ok 0#usize, ts, out) := by
  have hReady : stream.Tcp.row_ready TcpMem ts.host at_ = ok false := by
    rw [tcp_row_ready_eq rowRead]
    simp [hEmpty]
  have hMay : stream.Tcp.row_may_recv TcpMem ts.host at_ = ok true := by
    unfold stream.Tcp.row_may_recv
    rw [rowRead, Std.bind_ok]
    simp [hEst]
  unfold sockets.tcp_data.TcpSockets.recv_slice
  rw [lookup, Std.bind_ok]
  dsimp only
  rw [hReady, Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hMay, Std.bind_ok]
  simp

/-- Native `TcpSockets.recv_slice` on an `Established` row holding a single
contiguous readable run with sufficient window headroom: copies the exact run
into `out`, clears `recv_buffer` to `(start := 0, len := 0)`, and preserves
every other row, and the entries where no octet was shown before. -/
theorem tcpSockets_recv_slice_single_run_clear
    {ts : TcpSocks} {handle : sockets.TcpHandle} {at_ : Usize}
    {row : conn.Conn B G} {first second out : Slice U8}
    (storage : TcpStorageLaws TcpMem)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok at_))
    (rowRead : layer.Rows.row TcpRows ts.host.rows at_ = ok (some row))
    (hEst : row.incarnation.state = .Established)
    (hNotOrph : row.orphaned = false)
    (hReadyRuns : stream.ready_of BRef BMut ERef EMut row = ok (first, second))
    (hOneRun : second.length = 0)
    (hFullRun : first.len = row.recv_buffer.len)
    (hEarlyEmpty : row.early.len = 0#usize)
    (hColdRx : (row.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8)
    (hPos : 0 < first.length)
    (hFits : first.length ≤ out.length)
    (hWinWide : ∃ (win cap : U64),
      conn.Conn.receive_window BRef BMut ERef EMut
        { row with recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize } } = ok win ∧
      ring.Ring.capacity BRef BMut
        { row.recv_buffer with start := 0#usize, len := 0#usize } = ok (UScalar.cast .Usize cap) ∧
      ∃ prod, 2#u64 * win = ok prod ∧ ¬ (prod ≤ cap) ∧
      cap.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ after out' nextRow,
      sockets.tcp_data.TcpSockets.recv_slice tcp ts handle out = ok (.Ok first.len, after, out') ∧
      out'.val = first.val ++ out.val.drop first.length ∧
      out'.length = out.length ∧
      nextRow = { row with recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize } } ∧
      layer.Rows.row TcpRows after.host.rows at_ = ok (some nextRow) ∧
      layer.Rows.count TcpRows after.host.rows = layer.Rows.count TcpRows ts.host.rows ∧
      (∀ i, i ≠ at_ → layer.Rows.row TcpRows after.host.rows i = layer.Rows.row TcpRows ts.host.rows i) ∧
      (sockets.tcp_data.TcpSockets.shown_at tcp ts at_ = ok 0#usize → after.entries = ts.entries) ∧
      after.set = ts.set ∧ after.count = ts.count ∧ after.now = ts.now ∧
      after.pending = ts.pending ∧ after.room_given = ts.room_given ∧
      (∀ r' : C, (∃ put, layer.Rows.row_mut TcpRows ts.host.rows at_ = ok (some row, put) ∧
        put (some nextRow) = r') → after.host = { ts.host with clock := tcpCallClock ts, rows := r' }) := by
  obtain ⟨o, put, get, rowMut⟩ := storage.rows.1 ts.host.rows at_
  have eqRow := Library.ok_inj (get.symm.trans rowRead)
  subst o
  have hBufPos : row.recv_buffer.len > 0#usize := by
    change 0 < row.recv_buffer.len.val
    have hEq : first.len.val = row.recv_buffer.len.val := congrArg UScalar.val hFullRun
    have hLen : first.len.val = first.length := rfl
    omega
  have hRowReady : stream.Tcp.row_ready TcpMem ts.host at_ = ok true := by
    rw [tcp_row_ready_eq rowRead]
    simp [hBufPos]
  have hOutNotEmpty : core.slice.Slice.is_empty out = ok false := by
    unfold core.slice.Slice.is_empty
    have hNe : ¬ out.length = 0 := by omega
    simpa [Slice.len_val] using hNe
  have hSecondEmpty : core.slice.Slice.is_empty second = ok true := by
    unfold core.slice.Slice.is_empty
    simp [hOneRun]
  obtain ⟨out', hCopy, hBytes, hOutLen⟩ := stream_copy_prefix_fitting hPos hFits
  let clearedRing : ring.Ring B := { row.recv_buffer with start := 0#usize, len := 0#usize }
  let nextRow : conn.Conn B G := { row with recv_buffer := clearedRing }
  have hConsume : user.Conn.consume_nonempty BRef BMut ERef EMut row first.len = ok nextRow := by
    obtain ⟨win, cap, hWin, hCap, prod, hMul, hNotLe, hCapLt⟩ := hWinWide
    unfold user.Conn.consume_nonempty
    have hGe : first.len ≥ row.recv_buffer.len := by rw [hFullRun]
    simp only [hGe, hEarlyEmpty, decide_true, Bool.and_self, ↓reduceIte]
    unfold ring.Ring.clear
    simp only [Std.bind_ok, lift, hColdRx]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hEst, Std.bind_ok,
      Std.uncurry_apply_pair]
    have hNextSelf : ({ row with
        incarnation := { row.incarnation with state := conn.State.Established },
        recv_buffer := clearedRing } : conn.Conn B G) = nextRow := by
      dsimp only [nextRow, clearedRing]
      cases row with
      | mk inc a b c d e f g h =>
        cases inc; dsimp only at hEst ⊢; subst hEst; rfl
    rw [show ({ storage := row.recv_buffer.storage, start := 0#usize, len := 0#usize } : ring.Ring B) = clearedRing from rfl]
    rw [hNextSelf, hWin, Std.bind_ok, hCap, Std.bind_ok]
    have hCastBack : UScalar.cast .U64 (UScalar.cast .Usize cap : Usize) = cap := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, UScalar.cast_val_eq, Nat.mod_eq_of_lt hCapLt]
      exact Nat.mod_eq_of_lt cap.hBounds
    rw [hCastBack, hMul, Std.bind_ok, ite_eq_right hNotLe]
  let hostAfter : Tcp TM B G C O := { ts.host with
    clock := tcpCallClock ts
    rows := put (some nextRow) }
  have hReadAt : stream.Tcp.read_recv_at TcpMem ts.host ts.now at_ out =
      ok (.Ok (first.len, nextRow.owes), hostAfter, out') := by
    unfold stream.Tcp.read_recv_at
    rw [rowMut, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [ite_eq_right (by simp [hNotOrph]), hOutNotEmpty, Std.bind_ok]
    simp only [hBufPos, decide_true, Bool.false_eq_true, not_false_eq_true, Bool.and_self, ↓reduceIte]
    rw [hReadyRuns, Std.bind_ok, Std.uncurry_apply_pair, hCopy, Std.bind_ok,
      Std.uncurry_apply_pair, hSecondEmpty, Std.bind_ok]
    simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Std.bind_ok, Std.uncurry_apply_pair]
    rw [hConsume, Std.bind_ok, TcpLayerStepClock.step_clock_eq, Std.bind_ok,
      Std.uncurry_apply_pair, TcpLayerStepClock.stepped_eq]
    rfl
  obtain ⟨mid, moved, unshown, taken⟩ := StackEffect.TcpReadIntoRun.given_returns entriesLaw hReadAt
  let after : TcpSocks := StackEffect.tcpReadMarked nextRow.owes { mid with host := hostAfter }
  have hRecv : sockets.tcp_data.TcpSockets.recv_slice tcp ts handle out = ok (.Ok first.len, after, out') := by
    unfold sockets.tcp_data.TcpSockets.recv_slice
    rw [lookup, Std.bind_ok]
    dsimp only
    rw [hRowReady, Std.bind_ok]
    simp only [↓reduceIte]
    exact StackEffect.tcpSockets_read_into_effect.mpr taken
  obtain ⟨sameCount, rowsAfter⟩ := storage.rows.2.1 ts.host.rows at_ row put rowMut nextRow
  have hHostEq : after.host = hostAfter := by dsimp only [after]; cases nextRow.owes <;> rfl
  have frame := moved.frame
  have hAfterF : (sockets.tcp_data.TcpSockets.shown_at tcp ts at_ = ok 0#usize → after.entries = ts.entries) ∧
      after.set = ts.set ∧ after.count = ts.count ∧
      after.now = ts.now ∧ after.pending = ts.pending ∧ after.room_given = ts.room_given := by
    dsimp only [after]
    cases nextRow.owes <;> exact ⟨fun none_ => congrArg (·.entries) (unshown none_), congrArg (·.set) frame,
      congrArg (·.count) frame, congrArg (·.now) frame, congrArg (·.pending) frame, congrArg (·.room_given) frame⟩
  refine ⟨after, out', nextRow, hRecv, hBytes, hOutLen, rfl,
    (by rw [hHostEq]; exact (rowsAfter at_).trans (by rw [ite_eq_left rfl])),
    (by rw [hHostEq]; exact sameCount),
    (fun i hi => by rw [hHostEq]; exact (rowsAfter i).trans (by rw [ite_eq_right hi])),
    hAfterF.1, hAfterF.2.1, hAfterF.2.2.1, hAfterF.2.2.2.1, hAfterF.2.2.2.2.1, hAfterF.2.2.2.2.2,
    fun r' ⟨put', hMut', hEqR⟩ => by
      have hPutEq : put' = put := (Prod.mk.inj (Library.ok_inj (hMut'.symm.trans rowMut))).2
      rw [hHostEq, ← hEqR, hPutEq]⟩

/-! ### `TcpSockets.close` on `Established` and `CloseWait` -/

private theorem tcpSockets_drop_room_spec
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts : TcpSocks} {at_ : Usize} :
    ∃ ts1, sockets.tcp_calls.TcpSockets.drop_room tcp ts at_ = ok ts1 ∧
      ts1.host = ts.host ∧ ts1.set = ts.set ∧ ts1.count = ts.count ∧ ts1.now = ts.now ∧
      TcpEntriesMetaEq tcp ts ts1 ∧
      (∀ es e, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
        es[at_]? = some e → e.room = 0#usize →
        SliceMutId tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst → ts1 = ts) := by
  obtain ⟨es, back, hRef, hMut, hView⟩ := entriesLaw ts.entries
  have hGetMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es at_ =
      ok (es[at_]?, fun y => es.set_opt at_ y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
  let es' := match es[at_]? with
    | none => es.set_opt at_ none
    | some e => es.set_opt at_ (some { e with room := 0#usize })
  refine ⟨{ ts with entries := back es' }, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold sockets.tcp_calls.TcpSockets.drop_room
    rw [hMut, Std.bind_ok, Std.uncurry_apply_pair, hGetMut, Std.bind_ok, Std.uncurry_apply_pair]
    cases hAt : es[at_]? <;> simp [es', hAt]
  · exact slice_entries_meta_update entriesLaw hMut (slot := at_)
      (f := fun e => { e with room := 0#usize }) (fun _ => ⟨rfl, rfl, rfl⟩)
  · intro es0 e hRef0 hAt hRoom hId
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    have hEqS : es' = es := by
      dsimp only [es']
      rw [hAt]; dsimp only
      have hSameE : ({ e with room := 0#usize } : sockets.TcpEntry) = e := by
        cases e; dsimp only at hRoom ⊢; subst hRoom; rfl
      rw [hSameE]
      apply Slice.ext; rw [Slice.set_opt_val_eq, list_set_opt_some]
      have ⟨hLt, hEq⟩ := List.getElem?_eq_some_iff.mp hAt
      subst hEq; exact List.set_getElem_self hLt
    rw [hEqS, hId ts.entries es back hMut]

/-- A call at a time the host's clock has reached runs at that clock. -/
theorem effNow_idle {host : Tcp TM B G C O} {now : U64} (hClk : now ≤ host.clock) :
    effNow host now = host.clock := by
  have le := TcpLayerStepClock.callTime_le now
  have hLe : now.val ≤ host.clock.val := hClk
  apply UScalar.eq_of_val_eq
  rw [TcpLayerStepClock.effNow_val]
  omega

private theorem later_eq (clock now : U64) :
    (if clock > now then ok clock else ok now) = (ok (max clock now) : Result U64) := by
  split
  · rename_i ahead; rw [max_eq_left (le_of_lt ahead)]
  · rename_i behind; rw [max_eq_right (not_lt.mp behind)]

private theorem conn_unsent_zero_of_empty (row : conn.Conn B G)
    (hEmpty : row.send_buffer.len = 0#usize) :
    conn.Conn.unsent BRef BMut ERef EMut row = ok 0#u64 := by
  unfold conn.Conn.unsent seq.sub0; rw [hEmpty]
  have h0 : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
  simp only [Std.bind_ok, lift, h0]
  congr 1; apply UScalar.eq_of_val_eq
  change (max 0 (0 - (core.num.U64.saturating_sub row.incarnation.send.next row.incarnation.send.una).val)) %
    2 ^ 64 = 0
  simp

theorem tcpSockets_close_established_spec
    (storage : TcpStorageLaws TcpMem)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts : TcpSocks} {handle : sockets.TcpHandle} {at_ : Usize}
    {row : conn.Conn B G}
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok at_))
    (rowRead : layer.Rows.row TcpRows ts.host.rows at_ = ok (some row))
    (hEst : row.incarnation.state = .Established)
    (hNotOrph : row.orphaned = false)
    (hNoFin : row.incarnation.send.fin = .None)
    (hIdleOff : row.incarnation.idle = .Off)
    (hSendEmpty : row.send_buffer.len = 0#usize) :
    ∃ after nextRow,
      sockets.tcp_calls.TcpSockets.close tcp ts handle = ok (.Ok (), after) ∧
      nextRow = { row with
        incarnation := { row.incarnation with
          state := .FinWait1,
          cold_mask := row.incarnation.cold_mask &&& (~~~conn.COLD_IW),
          send := { row.incarnation.send with fin := .Queued } },
        now := max (effNow ts.host ts.now) row.now, owes := true, changed := true } ∧
      layer.Rows.row TcpRows after.host.rows at_ = ok (some nextRow) ∧
      layer.Rows.count TcpRows after.host.rows = layer.Rows.count TcpRows ts.host.rows ∧
      (∀ i, i ≠ at_ → layer.Rows.row TcpRows after.host.rows i = layer.Rows.row TcpRows ts.host.rows i) ∧
      after.set = ts.set ∧ after.count = ts.count ∧ after.now = ts.now ∧
      after.due_at = 0#u64 ∧ after.input = true ∧ after.touched = true ∧ after.called = true ∧
      TcpEntriesMetaEq tcp ts after := by
  obtain ⟨ts1, hDrop, hHost1, hSet1, hCnt1, hNow1, hMeta1, _⟩ :=
    tcpSockets_drop_room_spec (tcp := tcp) entriesLaw (ts := ts) (at_ := at_)
  obtain ⟨o, put, get, rowMut⟩ := storage.rows.1 ts.host.rows at_
  have eqRow := Library.ok_inj (get.symm.trans rowRead)
  subst o
  let clock := effNow ts.host ts.now
  let stepped : Tcp TM B G C O := { ts.host with clock }
  have hStepClk : Tcp.step_clock TcpMem ts.host ts.now = ok (clock, stepped) := by
    rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq]
  let nextRow : conn.Conn B G := { row with
    incarnation := { row.incarnation with
      state := .FinWait1,
      cold_mask := row.incarnation.cold_mask &&& (~~~conn.COLD_IW),
      send := { row.incarnation.send with fin := .Queued } },
    now := max clock row.now, owes := true, changed := true }
  have hRowSelf : ({ row with
      incarnation := { row.incarnation with state := conn.State.Established },
      orphaned := false, now := max clock row.now } : conn.Conn B G) = { row with now := max clock row.now } := by
    cases row with
    | mk inc a b c d e f g h =>
      cases inc; dsimp only at hEst hNotOrph ⊢; subst hEst; subst hNotOrph; rfl
  dsimp only at hRowSelf
  have hCloseConn : user.Conn.close BRef BMut ERef EMut { row with now := max clock row.now } = ok (.Ok (), nextRow) := by
    unfold user.Conn.close user.Conn.close_refusal
    simp only [hNoFin, hEst, ↓reduceIte, Std.bind_ok]
    unfold alive.Conn.idle_on
    simp only [hIdleOff, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    rw [conn_unsent_zero_of_empty (tcp := tcp)]; swap; exact hSendEmpty
    rw [Std.bind_ok]
    simp only [↓reduceIte, lift, Std.bind_ok, nextRow]
    cases row with
    | mk inc a b c d e f g h =>
      cases inc; dsimp only at hIdleOff ⊢; subst hIdleOff; rfl
  let repOwed : Bool := if nextRow.reports.pending then true else ts.host.reports_owed
  let hostAfter : Tcp TM B G C O := { stepped with rows := put (some nextRow), reports_owed := repOwed }
  have hCloseAt : stream.Tcp.close_at TcpMem ts.host ts.now at_ = ok (some (.Ok ()), hostAfter) := by
    unfold stream.Tcp.close_at
    rw [hStepClk, Std.bind_ok, Std.uncurry_apply_pair, rowMut, Std.bind_ok, Std.uncurry_apply_pair]
    simp only [hEst, Std.bind_ok, Std.uncurry_apply_pair, hNotOrph, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, later_eq]
    rw [hRowSelf, hCloseConn, Std.bind_ok, Std.uncurry_apply_pair]
    cases hRep : nextRow.reports.pending <;> simp [repOwed, hostAfter, stepped, hRep]
  let after : TcpSocks :=
    { ts1 with host := hostAfter, due_at := 0#u64, input := true, touched := true, called := true }
  have hClose : sockets.tcp_calls.TcpSockets.close tcp ts handle = ok (.Ok (), after) :=
    StackEffect.close_of_run (.taken (dropped := ts1) lookup hDrop (by rw [hHost1, hNow1]; exact hCloseAt) id)
  obtain ⟨sameCount, rowsAfter⟩ := storage.rows.2.1 ts.host.rows at_ row put rowMut nextRow
  refine ⟨after, nextRow, hClose, rfl, ?_, sameCount, ?_, hSet1, hCnt1, hNow1, rfl, rfl, rfl, rfl, ?_⟩
  · exact (rowsAfter at_).trans (by rw [ite_eq_left rfl])
  · intro i hi; exact (rowsAfter i).trans (by rw [ite_eq_right hi])
  · exact hMeta1

theorem tcpSockets_close_closeWait_spec
    (storage : TcpStorageLaws TcpMem)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts : TcpSocks} {handle : sockets.TcpHandle} {at_ : Usize}
    {row : conn.Conn B G}
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok at_))
    (rowRead : layer.Rows.row TcpRows ts.host.rows at_ = ok (some row))
    (hCw : row.incarnation.state = .CloseWait)
    (hNotOrph : row.orphaned = false)
    (hNoFin : row.incarnation.send.fin = .None)
    (hSendEmpty : row.send_buffer.len = 0#usize) :
    ∃ after nextRow,
      sockets.tcp_calls.TcpSockets.close tcp ts handle = ok (.Ok (), after) ∧
      nextRow = { row with
        incarnation := { row.incarnation with
          cold_mask := row.incarnation.cold_mask &&& (~~~conn.COLD_IW),
          send := { row.incarnation.send with fin := .Queued } },
        now := max (effNow ts.host ts.now) row.now, owes := true, changed := true } ∧
      layer.Rows.row TcpRows after.host.rows at_ = ok (some nextRow) ∧
      layer.Rows.count TcpRows after.host.rows = layer.Rows.count TcpRows ts.host.rows ∧
      (∀ i, i ≠ at_ → layer.Rows.row TcpRows after.host.rows i = layer.Rows.row TcpRows ts.host.rows i) ∧
      after.set = ts.set ∧ after.count = ts.count ∧ after.now = ts.now ∧
      after.due_at = 0#u64 ∧ after.input = true ∧ after.touched = true ∧ after.called = true ∧
      TcpEntriesMetaEq tcp ts after := by
  obtain ⟨ts1, hDrop, hHost1, hSet1, hCnt1, hNow1, hMeta1, _⟩ :=
    tcpSockets_drop_room_spec (tcp := tcp) entriesLaw (ts := ts) (at_ := at_)
  obtain ⟨o, put, get, rowMut⟩ := storage.rows.1 ts.host.rows at_
  have eqRow := Library.ok_inj (get.symm.trans rowRead)
  subst o
  let clock := effNow ts.host ts.now
  let stepped : Tcp TM B G C O := { ts.host with clock }
  have hStepClk : Tcp.step_clock TcpMem ts.host ts.now = ok (clock, stepped) := by
    rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq]
  let nextRow : conn.Conn B G := { row with
    incarnation := { row.incarnation with
      cold_mask := row.incarnation.cold_mask &&& (~~~conn.COLD_IW),
      send := { row.incarnation.send with fin := .Queued } },
    now := max clock row.now, owes := true, changed := true }
  have hRowSelf : ({ row with
      incarnation := { row.incarnation with state := conn.State.CloseWait },
      orphaned := false, now := max clock row.now } : conn.Conn B G) = { row with now := max clock row.now } := by
    cases row with
    | mk inc a b c d e f g h =>
      cases inc; dsimp only at hCw hNotOrph ⊢; subst hCw; subst hNotOrph; rfl
  dsimp only at hRowSelf
  have hCloseConn : user.Conn.close BRef BMut ERef EMut { row with now := max clock row.now } = ok (.Ok (), nextRow) := by
    unfold user.Conn.close user.Conn.close_refusal
    simp only [hNoFin, hCw, ↓reduceIte, Std.bind_ok]
    rw [conn_unsent_zero_of_empty (tcp := tcp)]; swap; exact hSendEmpty
    rw [Std.bind_ok]
    simp only [↓reduceIte, lift, Std.bind_ok, nextRow]
    cases row with
    | mk inc a b c d e f g h =>
      cases inc; dsimp only at hCw ⊢; subst hCw; rfl
  let repOwed : Bool := if nextRow.reports.pending then true else ts.host.reports_owed
  let hostAfter : Tcp TM B G C O := { stepped with rows := put (some nextRow), reports_owed := repOwed }
  have hCloseAt : stream.Tcp.close_at TcpMem ts.host ts.now at_ = ok (some (.Ok ()), hostAfter) := by
    unfold stream.Tcp.close_at
    rw [hStepClk, Std.bind_ok, Std.uncurry_apply_pair, rowMut, Std.bind_ok, Std.uncurry_apply_pair]
    simp only [hCw, Std.bind_ok, Std.uncurry_apply_pair, hNotOrph, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, later_eq]
    rw [hRowSelf, hCloseConn, Std.bind_ok, Std.uncurry_apply_pair]
    cases hRep : nextRow.reports.pending <;> simp [repOwed, hostAfter, stepped, hRep]
  let after : TcpSocks :=
    { ts1 with host := hostAfter, due_at := 0#u64, input := true, touched := true, called := true }
  have hClose : sockets.tcp_calls.TcpSockets.close tcp ts handle = ok (.Ok (), after) :=
    StackEffect.close_of_run (.taken (dropped := ts1) lookup hDrop (by rw [hHost1, hNow1]; exact hCloseAt) id)
  obtain ⟨sameCount, rowsAfter⟩ := storage.rows.2.1 ts.host.rows at_ row put rowMut nextRow
  refine ⟨after, nextRow, hClose, rfl, ?_, sameCount, ?_, hSet1, hCnt1, hNow1, rfl, rfl, rfl, rfl, ?_⟩
  · exact (rowsAfter at_).trans (by rw [ite_eq_left rfl])
  · intro i hi; exact (rowsAfter i).trans (by rw [ite_eq_right hi])
  · exact hMeta1

/-! ### `SocketSet.release_tcp` on an active queued-FIN `CloseWait` row and `Tcp.settle` -/

/-- Native `SocketSet.release_tcp` on a `CloseWait` row whose FIN is already
queued (`send.fin = .Queued`, `orphaned = false`): calls `TcpHostCall.Release`
(receiving `.Taken`) at the table's clock, which moves the host's clock and the
row's on to it when it is ahead, marks `row.orphaned := true`, sets `entries[at_]` to
`Use.Leaving` with `tag = 0#u64` and preserved `generation`, sets
`pending := true`, invalidates `handle`, and preserves every other row. -/
theorem socketSet_release_tcp_closeWait_queued_with_writeback
    (storage : TcpStorageLaws TcpMem)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss : Socks} {handle : sockets.TcpHandle} {at_ : Usize}
    {es : Slice sockets.TcpEntry} {e : sockets.TcpEntry} {row : conn.Conn B G}
    (hNz : handle.tag ≠ 0#u64)
    (lookup : sockets.tcp.TcpSockets.row_of tcp ss.tcp handle = ok (.Ok at_))
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hAt : es[at_]? = some e)
    (hOpened : e.opened = some row.generation)
    (rowRead : layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row))
    (hCw : row.incarnation.state = .CloseWait)
    (hNotOrph : row.orphaned = false)
    (hFinQ : row.incarnation.send.fin = .Queued) :
    ∃ ss' nextRow es',
      sockets.SocketSet.release_tcp tcp udp ss handle = ok (.Ok (), ss') ∧
      nextRow = { row with now := max (effNow ss.tcp.host ss.tcp.now) row.now, orphaned := true } ∧
      layer.Rows.row TcpRows ss'.tcp.host.rows at_ = ok (some nextRow) ∧
      layer.Rows.count TcpRows ss'.tcp.host.rows = layer.Rows.count TcpRows ss.tcp.host.rows ∧
      (∀ i, i ≠ at_ → layer.Rows.row TcpRows ss'.tcp.host.rows i = layer.Rows.row TcpRows ss.tcp.host.rows i) ∧
      ss'.udp = ss.udp ∧ ss'.tcp.set = ss.tcp.set ∧
      ss'.tcp.count = core.num.Usize.saturating_sub ss.tcp.count 1#usize ∧
      ss'.tcp.pending = true ∧ ss'.tcp.touched = true ∧ ss'.tcp.called = true ∧
      ss'.config_gen = ss.config_gen ∧ ss'.tcp.room_given = ss.tcp.room_given ∧
      (∀ r' : C, (∃ put', layer.Rows.row_mut TcpRows ss.tcp.host.rows at_ = ok (some row, put') ∧
        put' (some nextRow) = r') →
        ss'.tcp.host = { ss.tcp.host with
          clock := effNow ss.tcp.host ss.tcp.now, rows := r', reports_owed := ss.tcp.host.reports_owed || nextRow.reports.pending }) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss'.tcp.entries = ok es' ∧
      es'.length = es.length ∧
      (∃ e', es'[at_]? = some e' ∧ e'.tag = 0#u64 ∧ e'.state = .Leaving ∧ e'.generation = e.generation) ∧
      (∀ j, j ≠ at_ → es'[j]? = es[j]?) ∧
      sockets.tcp.TcpSockets.row_of tcp ss'.tcp handle = ok (.Err ()) ∧
      sockets.tcp.TcpSockets.status tcp ss'.tcp handle = ok (.Err ()) ∧
      ss'.tcp.input = true ∧ ss'.tcp.due_at = 0#u64 ∧ ss'.tcp.now = ss.tcp.now ∧
      es' = es.set_opt at_ (some { e with tag := 0#u64, state := .Leaving, opened := none, room := 0#usize }) := by
  obtain ⟨o, put, get, rowMut⟩ := storage.rows.1 ss.tcp.host.rows at_
  have eqRow := Library.ok_inj (get.symm.trans rowRead)
  subst o
  let nm : TcpName := { row := at_, generation := row.generation }
  have hNameAt : sockets.tcp.TcpSockets.name_at tcp ss.tcp at_ = ok (some nm) := by
    unfold sockets.tcp.TcpSockets.name_at
    rw [hRef, Std.bind_ok]
    have hGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es at_ =
        ok (some e) := by
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
      simpa using congrArg Result.ok hAt
    rw [hGet, Std.bind_ok]
    simp [hOpened, nm]
  let clock := effNow ss.tcp.host ss.tcp.now
  let stepped : Tcp TM B G C O := { ss.tcp.host with clock }
  have hStepClk : Tcp.step_clock TcpMem ss.tcp.host ss.tcp.now = ok (clock, stepped) := by
    rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq]
  let nextRow : conn.Conn B G := { row with now := max clock row.now, orphaned := true }
  have hRelApp : user.Conn.release_application BRef BMut ERef EMut row clock = ok nextRow := by
    unfold user.Conn.release_application
    simp only [hNotOrph, Bool.false_eq_true, ↓reduceIte, later_eq, Std.bind_ok]
    unfold user.Conn.close user.Conn.close_refusal
    simp only [hFinQ, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, hCw, nextRow]
    cases row with
    | mk inc a b c d e f g h =>
      cases inc; dsimp only at hCw ⊢; subst hCw; rfl
  let hostAfter : Tcp TM B G C O :=
    { stepped with rows := put (some nextRow), reports_owed := ss.tcp.host.reports_owed || nextRow.reports.pending }
  have hHostRel : Tcp.host_call TcpMem ss.tcp.host ss.tcp.now (.Release nm) = ok (.Taken, hostAfter) := by
    rw [TcpEffect.Tcp.host_call_eq, hStepClk, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [TcpEffect.Tcp.host_release_eq]
    have hNamedMut : stream.Tcp.named_mut TcpMem stepped nm =
        ok (some row, fun o1 =>
          { stepped with rows := put (some (match o1 with | some c1 => c1 | none => row)) }) := by
      unfold stream.Tcp.named_mut
      rw [rowMut, Std.bind_ok, Std.uncurry_apply_pair]
      unfold conn.Conn.matches_name
      simp [nm, hNotOrph, hCw]
      funext o1; cases o1 <;> rfl
    rw [hNamedMut, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [hRelApp, Std.bind_ok]
  obtain ⟨es0, back, hRef0, hMut0, hView0⟩ := entriesLaw ss.tcp.entries
  obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
  have hGetMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es at_ =
      ok (some e, fun y => es.set_opt at_ y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice
    change ok (es[at_]?, fun y => es.set_opt at_ y) = _; rw [hAt]
  let e' : sockets.TcpEntry := { e with tag := 0#u64, state := .Leaving, opened := none, room := 0#usize }
  let es' : Slice sockets.TcpEntry := es.set_opt at_ (some e')
  let tsAfter : TcpSocks :=
    { ss.tcp with
      host := hostAfter,
      entries := back es',
      count := core.num.Usize.saturating_sub ss.tcp.count 1#usize,
      due_at := 0#u64,
      input := true,
      touched := true,
      called := true,
      pending := true }
  have hRel : sockets.SocketSet.release_tcp tcp udp ss handle =
      ok (.Ok (), { ss with tcp := tsAfter }) := by
    unfold sockets.SocketSet.release_tcp
    rw [lookup, Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    unfold sockets.tcp.TcpSockets.release
    rw [hNameAt, Std.bind_ok]
    dsimp only
    rw [hHostRel, Std.bind_ok, Std.uncurry_apply_pair]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    unfold sockets.tcp.TcpSockets.leave
    rw [hMut0, Std.bind_ok, Std.uncurry_apply_pair, hGetMut, Std.bind_ok, Std.uncurry_apply_pair]
    simp [lift, sockets.tcp.TcpSockets.mark_input, tsAfter, es', e']
  obtain ⟨sameCount, rowsAfter⟩ := storage.rows.2.1 ss.tcp.host.rows at_ row put rowMut nextRow
  have hLen' : es'.length = es.length := by simp [es', Slice.length]
  have hRef' : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref tsAfter.entries = ok es' :=
    hView0 es' hLen'
  have hi : at_.val < es.val.length := (List.getElem?_eq_some_iff.mp hAt).1
  have hInvalid := socketSet_release_tcp_invalidates_handle entriesLaw hNz hRel
  refine ⟨{ ss with tcp := tsAfter }, nextRow, es', hRel, rfl,
    (rowsAfter at_).trans (by rw [ite_eq_left rfl]), sameCount,
    fun i hiNe => (rowsAfter i).trans (by rw [ite_eq_right hiNe]),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (fun r' ⟨put', hMut', hEqR⟩ => by
      have hPutEq : put' = put := (Prod.mk.inj (Library.ok_inj (hMut'.symm.trans rowMut))).2
      rw [← hEqR, hPutEq]),
    hRef', hLen',
    ⟨e', slice_set_opt_some_getElem?_self es at_ e' hi, rfl, rfl, rfl⟩,
    fun j hNe => slice_set_opt_some_getElem?_ne es at_ j e' (Ne.symm hNe),
    hInvalid.2.2.2.1, hInvalid.2.2.2.2, rfl, rfl, rfl, rfl⟩

/-- The queued-FIN release with its native row, metadata and refusal readbacks. -/
theorem socketSet_release_tcp_closeWait_queued_spec
    (storage : TcpStorageLaws TcpMem)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss : Socks} {handle : sockets.TcpHandle} {at_ : Usize}
    {es : Slice sockets.TcpEntry} {e : sockets.TcpEntry} {row : conn.Conn B G}
    (hNz : handle.tag ≠ 0#u64)
    (lookup : sockets.tcp.TcpSockets.row_of tcp ss.tcp handle = ok (.Ok at_))
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hAt : es[at_]? = some e)
    (hOpened : e.opened = some row.generation)
    (rowRead : layer.Rows.row TcpRows ss.tcp.host.rows at_ = ok (some row))
    (hCw : row.incarnation.state = .CloseWait)
    (hNotOrph : row.orphaned = false)
    (hFinQ : row.incarnation.send.fin = .Queued) :
    ∃ ss' nextRow es',
      sockets.SocketSet.release_tcp tcp udp ss handle = ok (.Ok (), ss') ∧
      nextRow = { row with now := max (effNow ss.tcp.host ss.tcp.now) row.now, orphaned := true } ∧
      layer.Rows.row TcpRows ss'.tcp.host.rows at_ = ok (some nextRow) ∧
      layer.Rows.count TcpRows ss'.tcp.host.rows = layer.Rows.count TcpRows ss.tcp.host.rows ∧
      (∀ i, i ≠ at_ → layer.Rows.row TcpRows ss'.tcp.host.rows i = layer.Rows.row TcpRows ss.tcp.host.rows i) ∧
      ss'.udp = ss.udp ∧ ss'.tcp.set = ss.tcp.set ∧
      ss'.tcp.count = core.num.Usize.saturating_sub ss.tcp.count 1#usize ∧
      ss'.tcp.pending = true ∧ ss'.tcp.touched = true ∧ ss'.tcp.called = true ∧
      ss'.config_gen = ss.config_gen ∧ ss'.tcp.room_given = ss.tcp.room_given ∧
      (∀ r' : C, (∃ put', layer.Rows.row_mut TcpRows ss.tcp.host.rows at_ = ok (some row, put') ∧
        put' (some nextRow) = r') →
        ss'.tcp.host = { ss.tcp.host with
          clock := effNow ss.tcp.host ss.tcp.now, rows := r', reports_owed := ss.tcp.host.reports_owed || nextRow.reports.pending }) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss'.tcp.entries = ok es' ∧
      es'.length = es.length ∧
      (∃ e', es'[at_]? = some e' ∧ e'.tag = 0#u64 ∧ e'.state = .Leaving ∧ e'.generation = e.generation) ∧
      (∀ j, j ≠ at_ → es'[j]? = es[j]?) ∧
      sockets.tcp.TcpSockets.row_of tcp ss'.tcp handle = ok (.Err ()) ∧
      sockets.tcp.TcpSockets.status tcp ss'.tcp handle = ok (.Err ()) := by
  obtain ⟨after, next, entries, run, row, selected, rows, others, udp, set, count, pending, touched,
    called, config, room, host, readEntries, length, leaving, otherEntries, stale, status, _⟩ :=
    socketSet_release_tcp_closeWait_queued_with_writeback storage entriesLaw hNz lookup hRef hAt
      hOpened rowRead hCw hNotOrph hFinQ
  exact ⟨after, next, entries, run, row, selected, rows, others, udp, set, count, pending, touched,
    called, config, room, host, readEntries, length, leaving, otherEntries, stale, status⟩

/-- Direct `Tcp.settle` specification for a settled `Closed` row with no pending
reports, no reset, and no prepared slot on `at_`: returns `true`, resets row
`at_` in place via `reset_closed_in_place`, and preserves every other row. -/
theorem tcp_settle_closed_row_spec
    (storage : TcpStorageLaws TcpMem)
    {host : Tcp TM B G C O} {at_ : Usize} {row : conn.Conn B G}
    (rowRead : layer.Rows.row TcpRows host.rows at_ = ok (some row))
    (hClosed : row.incarnation.state = .Closed)
    (hNoRep : row.reports.pending = false)
    (hNoRst : row.reset = .None)
    (hPrep : host.prepared = .Nothing) :
    ∃ host' rowReset,
      Tcp.settle TcpMem host at_ = ok (true, host') ∧
      conn.Conn.reset_closed_in_place BRef BMut ERef EMut row = ok rowReset ∧
      layer.Rows.row TcpRows host'.rows at_ = ok (some rowReset) ∧
      layer.Rows.count TcpRows host'.rows = layer.Rows.count TcpRows host.rows ∧
      (∀ i, i ≠ at_ → layer.Rows.row TcpRows host'.rows i = layer.Rows.row TcpRows host.rows i) ∧
      host'.clock = host.clock ∧ host'.prepared = .Nothing ∧ host'.owed_len = host.owed_len := by
  obtain ⟨o, put, get, rowMut⟩ := storage.rows.1 host.rows at_
  have eqRow := Library.ok_inj (get.symm.trans rowRead)
  subst o
  obtain ⟨rowReset, hReset⟩ : ∃ rowReset, conn.Conn.reset_closed_in_place BRef BMut ERef EMut row = ok rowReset := by
    have hiw : congestion.initial_window conn.DEFAULT_MSS_V4 = ok 2144#u64 := by
      rw [conn.DEFAULT_MSS_V4_eq]; unfold congestion.initial_window
      rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]; rfl
    have hcg := TcpEffect.Congestion.new_of_iw hiw
    let rtoVal : U128 := UScalar.cast .U128 fictionet_core.rtt.TcpConfig.DEFAULT.initial_rto
    have hrtt : fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT =
        ok { estimate := none, rto := rtoVal, backoffs := 0#u8, short_syn_timeout := false } := by
      unfold fictionet_core.rtt.Tcp.new; simp [lift, rtoVal]
    simp only [conn.Conn.reset_closed_in_place_eq, conn.Incarnation.EMPTY_eq, hcg, hrtt, Std.bind_ok,
      TcpEffect.ring_clear_eq, TcpEffect.runs_clear_eq, TcpEffect.flight_clear_eq]
    exact ⟨_, rfl⟩
  let host' : Tcp TM B G C O := { host with rows := put (some rowReset) }
  have hSettle : Tcp.settle TcpMem host at_ = ok (true, host') := by
    rw [TcpEffect.Tcp.settle_eq, rowRead, Std.bind_ok]
    simp only [hClosed, hNoRep, hNoRst, hPrep, Bool.or_false, decide_eq_true_eq, not_true_eq_false,
      ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, rowMut, hReset]
    simp [host', hPrep]
  obtain ⟨sameCount, rowsAfter⟩ := storage.rows.2.1 host.rows at_ row put rowMut rowReset
  refine ⟨host', rowReset, hSettle, hReset,
    (rowsAfter at_).trans (by rw [ite_eq_left rfl]), sameCount,
    fun i hi => (rowsAfter i).trans (by rw [ite_eq_right hi]), rfl, hPrep, rfl⟩

end TcpApplicationOps

#print axioms tcpSockets_recv_slice_invalid_handle
#print axioms tcpSockets_send_slice_invalid_handle
#print axioms tcpSockets_peek_slice_invalid_handle
#print axioms tcpSockets_consume_invalid_handle
#print axioms tcpSockets_close_invalid_handle
#print axioms socketSet_release_tcp_invalid_handle
#print axioms tcpSockets_recv_slice_empty_established
#print axioms tcpSockets_recv_slice_single_run_clear
#print axioms tcpSockets_close_established_spec
#print axioms tcpSockets_close_closeWait_spec
#print axioms socketSet_release_tcp_closeWait_queued_spec
#print axioms tcp_settle_closed_row_spec

end StackGlue.Poll
