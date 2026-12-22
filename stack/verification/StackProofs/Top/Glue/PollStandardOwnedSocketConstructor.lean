import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage
import StackProofs.Top.Glue.PollStandardInterfaceConstructor
import TcpLayer.Step.Start.TcpStartsNetDefault
import TcpLayer.Lemmas.Seat.SettleKeeps
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Output.ShiftFor
import TcpLayer.Effect.Seq.ClockAt
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.LayerPrepare
import UdpLayer.Effect.AnyGroup
import UdpLayer.Effect.Source4Of
import StackProofs.Top.Glue.PollConfiguredPublicApplications
import UdpLayer.Top.InUse
import TcpLayer.Top.Calls.InUse
import StackProofs.Effect.Stack.SocketSetNew

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private def vecOf {α : Type} (xs : List α) (bound : xs.length ≤ Usize.max) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs bound

private theorem vecOf_len {α : Type} (xs : List α) (bound : xs.length ≤ Usize.max) :
    (vecOf xs bound).slice.len.val = xs.length := by
  simp [vecOf, alloc.vec.Vec.from, Slice.len]

private theorem vecOf_length {α : Type} (xs : List α) (bound : xs.length ≤ Usize.max) :
    (vecOf xs bound).slice.length = xs.length := by
  simp [vecOf, alloc.vec.Vec.from, Slice.length]

private theorem vec_read {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α).as_ref v = ok v.slice := rfl

private theorem vec_write {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α).as_mut v = ok (v.slice, alloc.vec.Vec.mk) := rfl

private abbrev vectorRows (α : Type) : layer.Rows (alloc.vec.Vec α) α :=
  layer.Rows.Blanket (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α)

private theorem vector_row {α : Type} (v : alloc.vec.Vec α) (idx : Usize) :
    (vectorRows α).row v idx = ok v.slice.val[idx.val]? := by
  unfold vectorRows layer.Rows.Blanket
  change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α) v idx = _
  unfold layer.Rows.Blanket.row
  exact thenOk (vec_read _) rfl

private theorem vector_row_mut {α : Type} (v : alloc.vec.Vec α) (idx : Usize) :
    (vectorRows α).row_mut v idx =
      ok (v.slice.val[idx.val]?, fun next => alloc.vec.Vec.mk (v.slice.set_opt idx next)) := by
  unfold vectorRows layer.Rows.Blanket
  change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α) v idx = _
  unfold layer.Rows.Blanket.row_mut
  refine thenOk (vec_write _) ?_
  change (do
    let (old, back) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v.slice idx
    ok (old, fun next => alloc.vec.Vec.mk (back next))) = _
  apply thenOk
  · rfl
  · rfl

private theorem vector_count {α : Type} (v : alloc.vec.Vec α) :
    (vectorRows α).count v = ok v.slice.len :=
  thenOk (vec_read _) rfl

section Tcp

open fictionet_layer_tcp

private abbrev Row := conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private def buffer : alloc.vec.Vec U8 := vecOf (List.replicate 8192 0#u8) (by rw [List.length_replicate]; scalar_tac)
private def runs : alloc.vec.Vec assemble.Run :=
  vecOf (List.replicate 8 assemble.Run.EMPTY) (by rw [List.length_replicate]; scalar_tac)
private def sentRuns : alloc.vec.Vec assemble.Run :=
  vecOf (List.replicate 120 assemble.Run.EMPTY) (by rw [List.length_replicate]; scalar_tac)
private def owed : alloc.vec.Vec Owed := vecOf (List.replicate 4 NO_RESET) (by rw [List.length_replicate]; scalar_tac)
private def oneRow (row : Row) : alloc.vec.Vec Row := vecOf [row] (by scalar_tac)
private def tcpCfg := TcpLayerTopStart.defaultConfig

private theorem buffer_size : buffer.slice.len = 8192#usize := by
  apply UScalar.eq_of_val_eq
  unfold buffer
  rw [vecOf_len, List.length_replicate]
  rfl

private theorem runs_size : runs.slice.len = 8#usize := by
  apply UScalar.eq_of_val_eq
  unfold runs
  rw [vecOf_len, List.length_replicate]
  rfl

private theorem buffer_read :
    (do let slice ← bRef.as_ref buffer; ok slice.len) = ok 8192#usize :=
  thenOk (vec_read buffer) (congrArg ok buffer_size)

private theorem runs_read :
    (do let slice ← eRef.as_ref runs; ok slice.len) = ok 8#usize :=
  thenOk (vec_read runs) (congrArg ok runs_size)

private theorem initial_tcp_row :
    ∃ row : Row, conn.Conn.closed_with_flight bRef bMut eRef eMut buffer buffer runs runs sentRuns = ok row ∧
      ring.Ring.capacity bRef bMut row.recv_buffer = ok 8192#usize ∧
      ring.Ring.capacity bRef bMut row.send_buffer = ok 8192#usize ∧
      assemble.Runs.capacity eRef eMut row.early = ok 8#usize ∧
      assemble.Runs.capacity eRef eMut row.sacked = ok 8#usize := by
  unfold conn.Conn.closed_with_flight conn.Conn.with_flight_arena ring.Ring.new assemble.Runs.new
    flight.Flight.new
  have initial : congestion.initial_window conn.DEFAULT_MSS_V4 = ok 2144#u64 := by
    rw [conn.DEFAULT_MSS_V4_eq]
    unfold congestion.initial_window
    rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    rfl
  have cwnd := TcpEffect.Congestion.new_of_iw initial
  let rto : U128 := UScalar.cast .U128 fictionet_core.rtt.TcpConfig.DEFAULT.initial_rto
  have rtt : fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT =
      ok { estimate := none, rto := rto, backoffs := 0#u8, short_syn_timeout := false } := by
    unfold fictionet_core.rtt.Tcp.new
    simp [lift, rto]
  simp only [conn.Incarnation.EMPTY_eq, Std.bind_ok, core.option.Option.is_some, Option.isSome, ↓reduceIte, cwnd, rtt]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · exact buffer_read
  · exact buffer_read
  · exact runs_read
  · exact runs_read

private theorem row_count_one (row : Row) : tcpRows.count (oneRow row) = ok 1#usize := by
  change (do let entries ← (alloc.vec.Vec.Insts.CoreConvertAsRefSlice Row).as_ref (oneRow row)
             ok entries.len) = _
  exact thenOk (vec_read _) (congrArg ok (UScalar.eq_of_val_eq (vecOf_len [row] _)))

private theorem row_at_zero (row : Row) : tcpRows.row (oneRow row) 0#usize = ok (some row) := by
  exact vector_row (oneRow row) 0#usize

private theorem row_mut_zero (row : Row) :
    tcpRows.row_mut (oneRow row) 0#usize =
      ok (some row, fun next => alloc.vec.Vec.mk ((oneRow row).slice.set_opt 0#usize next)) :=
  vector_row_mut (oneRow row) 0#usize

private theorem row_replace (row next : Row) :
    alloc.vec.Vec.mk ((oneRow row).slice.set_opt 0#usize (some next)) = oneRow next := by
  rfl

private theorem tcp_reset (row : Row) :
    ∃ next, memory.reset_rows bRef bMut eRef eMut tcpRows (oneRow row) = ok (oneRow next) ∧
      next.incarnation.state = .Closed ∧ next.owes = false ∧
      next.incarnation.timers.wake = seq.FAR := by
  obtain ⟨next, reset⟩ := TcpLayerSeat.reset_closed_in_place_total (mem := vecTcpMemory) row
  refine ⟨next, ?_, ?_⟩
  swap
  · rw [conn.Conn.reset_closed_in_place_eq] at reset
    obtain ⟨inc, init, reset⟩ := TcpLayerScoreboard.bind_ok_inv reset
    obtain ⟨_, -, reset⟩ := TcpLayerScoreboard.bind_ok_inv reset
    obtain ⟨_, -, reset⟩ := TcpLayerScoreboard.bind_ok_inv reset
    obtain ⟨_, -, reset⟩ := TcpLayerScoreboard.bind_ok_inv reset
    obtain ⟨_, -, reset⟩ := TcpLayerScoreboard.bind_ok_inv reset
    obtain ⟨_, -, reset⟩ := TcpLayerScoreboard.bind_ok_inv reset
    obtain rfl := TcpLayerScoreboard.ok_inj reset
    rw [conn.Incarnation.EMPTY_eq] at init
    obtain ⟨_, -, init⟩ := TcpLayerScoreboard.bind_ok_inv init
    obtain ⟨_, -, init⟩ := TcpLayerScoreboard.bind_ok_inv init
    obtain rfl := TcpLayerScoreboard.ok_inj init
    exact ⟨rfl, rfl, by simp [conn.Timers.NONE_eq]⟩
  unfold memory.reset_rows
  rw [row_count_one, Std.bind_ok, memory.reset_rows_loop]
  simp only [show (0#usize : Usize) < 1#usize by decide, ↓reduceIte]
  refine thenOk (row_mut_zero row) ?_
  have rowReset : (do
      let fresh ← conn.Conn.reset_closed_in_place bRef bMut eRef eMut row
      ok (alloc.vec.Vec.mk ((oneRow row).slice.set_opt 0#usize (some fresh)))) = ok (oneRow next) :=
    thenOk reset (congrArg ok (row_replace row next))
  refine thenOk rowReset ?_
  rw [StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok, memory.reset_rows_loop]
  simp

private theorem tcp_layout_fits (row : Row)
    (rx : ring.Ring.capacity bRef bMut row.recv_buffer = ok 8192#usize)
    (tx : ring.Ring.capacity bRef bMut row.send_buffer = ok 8192#usize)
    (early : assemble.Runs.capacity eRef eMut row.early = ok 8#usize)
    (sacked : assemble.Runs.capacity eRef eMut row.sacked = ok 8#usize) :
    memory.buffers_fit bRef bMut eRef eMut tcpRows (oneRow row) (TcpEffect.layoutOf tcpCfg) = ok true := by
  have half : (8192#usize : Usize) ≤ TcpEffect.maxHalf := by
    change 8192 ≤ TcpEffect.maxHalf.val
    rw [TcpEffect.maxHalf_val]
    scalar_tac
  have fits : memory.row_fits bRef bMut eRef eMut row (TcpEffect.layoutOf tcpCfg) = ok true := by
    apply (TcpEffect.row_fits_effect _ _ _ _ _ _ _).2
    exact .runs ⟨rx, tx⟩ ⟨le_rfl, half, le_rfl, half⟩
      ⟨TcpEffect.shift_for_eq _, TcpEffect.shift_for_eq _⟩ early sacked rfl
  unfold memory.buffers_fit
  rw [row_count_one, Std.bind_ok, memory.buffers_fit_loop]
  simp only [show (0#usize : Usize) < 1#usize by decide, ↓reduceIte]
  refine thenOk (row_at_zero row) ?_
  refine thenOk fits ?_
  simp only [↓reduceIte, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok]
  rw [memory.buffers_fit_loop]
  simp

/-- The unused TCP allocation contains one reset row and has no queued work. -/
structure OwnedTcpIdle (tcp : AppVecTcpHost) : Prop where
  row : ∃ next : Row, tcp.rows = oneRow next ∧ next.incarnation.state = .Closed ∧
    next.owes = false ∧ next.incarnation.timers.wake = seq.FAR ∧ tcpRows.row tcp.rows 0#usize = ok (some next)
  count : tcpRows.count tcp.rows = ok 1#usize
  owed : tcp.owed_len = 0#usize
  deferred : tcp.deferred_mask = 0#u8
  prepared : tcp.prepared = .Nothing

/-- Preparing the unused native TCP host leaves the reset row and host unchanged. -/
theorem OwnedTcpIdle.prepare {tcp : AppVecTcpHost} (idle : OwnedTcpIdle tcp) (now : U64) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory tcp now =
      ok (none, tcp) := by
  obtain ⟨row, rows, closed, noOwed, far, _⟩ := idle.row
  have scan (time : U64) :
      Tcp.offer vecTcpMemory tcp 0#usize time = ok (none, tcp) := by
    rw [TcpEffect.Tcp.offer_eq]
    have read := rows ▸ row_mut_zero row
    apply thenOk read
    simp [TcpLayerTier1.offerWakeActive, far, closed, noOwed]
    cases tcp
    cases rows
    rfl
  have start : (if tcp.turn < 1#usize then ok tcp.turn else ok (0#usize : Usize)) = ok 0#usize := by
    split
    · congr
      apply UScalar.eq_of_val_eq
      scalar_tac
    · rfl
  rw [TcpEffect.Tcp.layer_prepare_eq, TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq]
  simp only [Std.bind_ok, idle.owed, idle.deferred, lt_irrefl, decide_false, bne_self_eq_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, idle.count, show (0#usize : Usize) < 1#usize by decide, start]
  rw [TcpEffect.Tcp.choose_len_loop1_eq _ _ _ _ _ _ (by decide) (by decide), scan, Std.bind_ok]
  simp [StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl]
  cases tcp
  cases idle.prepared
  rfl

private theorem owned_tcp_constructor (key : Array U8 32#usize) :
    ∃ row tcp, Tcp.new vecTcpMemory tcpCfg { rows := oneRow row, owed := owed } key = ok (some tcp) ∧
      tcpRows.count tcp.rows = ok 1#usize ∧ OwnedTcpIdle tcp ∧ tcp.reports_owed = false := by
  obtain ⟨row, _, rx, tx, early, sacked⟩ := initial_tcp_row
  obtain ⟨next, reset, closed, noOwed, far⟩ := tcp_reset row
  have half : (8192#usize : Usize) ≤ TcpEffect.maxHalf := by
    change 8192 ≤ TcpEffect.maxHalf.val
    rw [TcpEffect.maxHalf_val]
    scalar_tac
  have owedHalf : (4#usize : Usize) ≤ TcpEffect.maxHalf := by
    change 4 ≤ TcpEffect.maxHalf.val
    rw [TcpEffect.maxHalf_val]
    scalar_tac
  have owedRead : vecTcpMemory.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref owed = ok owed.slice := rfl
  have owedSize : owed.slice.len = 4#usize := rfl
  have cfgRx : tcpCfg.receive_bytes = 8192#usize := rfl
  have cfgTx : tcpCfg.send_bytes = 8192#usize := rfl
  have needRows : (TcpEffect.layoutOf tcpCfg).rows = 1#usize := rfl
  have needOwed : (TcpEffect.layoutOf tcpCfg).owed = 4#usize := rfl
  refine ⟨row, ?_⟩
  rw [TcpEffect.Tcp.new_eq, TcpEffect.max_half_eq, Std.bind_ok]
  simp only [cfgRx, cfgTx, not_lt_of_ge half, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [TcpEffect.layout_eq, Std.bind_ok, row_count_one, Std.bind_ok]
  simp only [needRows, lt_irrefl, ↓reduceIte, owedRead, Std.bind_ok, owedSize, needOwed,
    show (4#usize : Usize) ≠ 0#usize by decide, not_lt_of_ge owedHalf,
    decide_false, Bool.or_self, Bool.false_eq_true, tcp_layout_fits row rx tx early sacked, reset]
  exact ⟨_, rfl, row_count_one next, ⟨⟨next, rfl, closed, noOwed, far, row_at_zero next⟩, row_count_one next, rfl, rfl, rfl⟩, rfl⟩

end Tcp

section Udp

open fictionet_layer_udp

private abbrev UdpRow := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev udpMem := vecUdpMemory .Off
private abbrev udpRows := udpMem.fictionet_corelayerRowsSelf_RowsSocketInst
private abbrev metaRead := udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := udpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

private def queue : Queue (alloc.vec.Vec Meta) (alloc.vec.Vec U8) :=
  { «meta» := vecOf [Meta.EMPTY, Meta.EMPTY] (by scalar_tac),
    payload := vecOf (List.replicate 1452 0#u8) (by rw [List.length_replicate]; scalar_tac)
    start := 0#usize, len := 0#usize, tail := 0#usize }

private def emptyUdpRow : UdpRow :=
  { port := 0#u16, deferred := false, wait_v6 := .None, address := none,
    checked4 := .Unchecked, checked6 := .Unchecked, remote := none,
    bootstrap := .Off, rx := queue, tx := queue }

private def udpCfg : memory.Config := ⟨2#usize, 2#usize, 1452#usize⟩
private def udpLayout : memory.Layout := ⟨2#usize, 2#usize, 1452#usize, 8#usize, 5808#usize⟩
private def udpHost (key : Array U8 32#usize) : memory.HostConfig :=
  { memory.HostConfig.ZERO with ephemeral_key := key }
private abbrev emptyAddresses := fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
private theorem usize_mul (a b out : Usize) (value : a.val * b.val = out.val) :
    a * b = ok out := by
  obtain ⟨x, run, exactValue⟩ := StackDifftest.ok_of_spec
    (Usize.mul_spec (x := a) (y := b) (by rw [value]; scalar_tac))
  rwa [UScalar.eq_of_val_eq (exactValue.trans value)] at run

private def udpArenas : AppVecUdpArenas :=
  { rows := vecOf [emptyUdpRow, emptyUdpRow] (by scalar_tac), addresses := emptyAddresses }

private theorem udp_count : udpRows.count udpArenas.rows = ok 2#usize :=
  vector_count _

private theorem udp_row (idx : Usize) (valid : idx = 0#usize ∨ idx = 1#usize) :
    udpRows.row udpArenas.rows idx = ok (some emptyUdpRow) := by
  rcases valid with rfl | rfl <;> exact vector_row _ _

private theorem udp_row_mut (idx : Usize) (valid : idx = 0#usize ∨ idx = 1#usize) :
    udpRows.row_mut udpArenas.rows idx =
      ok (some emptyUdpRow, fun x => alloc.vec.Vec.mk (udpArenas.rows.slice.set_opt idx x)) := by
  rcases valid with rfl | rfl <;> exact vector_row_mut _ _

private theorem udp_queues_fit :
    memory.queues_fit metaRead metaWrite payloadRead payloadWrite udpRows udpArenas.rows udpLayout = ok true := by
  have halves : (core.num.Usize.MAX / 2#usize : Result Usize) = ok TcpEffect.maxHalf :=
    by simpa only [fictionet_layer_tcp.memory.MAX_HALF] using TcpEffect.max_half_eq
  have metaLen : queue.meta.slice.len = 2#usize := rfl
  have payloadLen : queue.payload.slice.len = 1452#usize := by
    apply UScalar.eq_of_val_eq
    change (vecOf (List.replicate 1452 0#u8) _).slice.len.val = 1452
    rw [vecOf_len, List.length_replicate]
  have fitMeta : ¬ ((2#usize : Usize) > TcpEffect.maxHalf) := by
    change ¬ TcpEffect.maxHalf.val < 2
    rw [TcpEffect.maxHalf_val]
    scalar_tac
  have fitPayload : ¬ ((1452#usize : Usize) > TcpEffect.maxHalf) := by
    change ¬ TcpEffect.maxHalf.val < 1452
    rw [TcpEffect.maxHalf_val]
    scalar_tac
  unfold memory.queues_fit
  refine thenOk halves (thenOk udp_count ?_)
  have done : memory.queues_fit_loop metaRead payloadRead udpRows udpArenas.rows udpLayout
      TcpEffect.maxHalf 2#usize 2#usize = ok true := by
    rw [memory.queues_fit_loop]; simp
  have step (idx next : Usize) (valid : idx = 0#usize ∨ idx = 1#usize)
      (advance : idx + 1#usize = ok next)
      (after : memory.queues_fit_loop metaRead payloadRead udpRows udpArenas.rows udpLayout
        TcpEffect.maxHalf 2#usize next = ok true) :
      memory.queues_fit_loop metaRead payloadRead udpRows udpArenas.rows udpLayout
        TcpEffect.maxHalf 2#usize idx = ok true := by
    have within : idx < 2#usize := by rcases valid with rfl | rfl <;> decide
    rw [memory.queues_fit_loop]
    simp only [within, ↓reduceIte]
    refine thenOk (udp_row idx valid) ?_
    refine thenOk (vec_read queue.meta) (thenOk (vec_read queue.meta)
      (thenOk (vec_read queue.payload) (thenOk (vec_read queue.payload) ?_)))
    simpa only [udpLayout, metaLen, payloadLen, fitMeta, fitPayload, advance, Std.bind_ok,
      decide_false, Bool.false_eq_true, ↓reduceIte, lt_irrefl, Bool.or_self, Bool.or_false] using after
  exact step _ _ (Or.inl rfl) (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
    (step _ _ (Or.inr rfl) (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl) done)

private theorem udp_reset :
    Udp.new_loop udpMem 2#usize udpArenas.rows 0#usize = ok udpArenas.rows := by
  have done : Udp.new_loop udpMem 2#usize udpArenas.rows 2#usize = ok udpArenas.rows := by
    rw [Udp.new_loop]; simp
  have closed : Socket.close metaRead metaWrite payloadRead payloadWrite emptyUdpRow = ok emptyUdpRow := by
    unfold Socket.close
    apply thenOk
    · rfl
    · rfl
  have clear : Queue.clear metaRead metaWrite payloadRead payloadWrite queue = ok queue := rfl
  have step (idx next : Usize) (valid : idx = 0#usize ∨ idx = 1#usize)
      (advance : idx + 1#usize = ok next)
      (after : Udp.new_loop udpMem 2#usize udpArenas.rows next = ok udpArenas.rows) :
      Udp.new_loop udpMem 2#usize udpArenas.rows idx = ok udpArenas.rows := by
    have within : idx < 2#usize := by rcases valid with rfl | rfl <;> decide
    have restore : alloc.vec.Vec.mk (udpArenas.rows.slice.set_opt idx (some emptyUdpRow)) = udpArenas.rows := by
      rcases valid with rfl | rfl <;> rfl
    have resetRow : (do
        let row ← Socket.close metaRead metaWrite payloadRead payloadWrite emptyUdpRow
        let tx ← Queue.clear metaRead metaWrite payloadRead payloadWrite row.tx
        ok (alloc.vec.Vec.mk (udpArenas.rows.slice.set_opt idx
          (some { row with deferred := false, wait_v6 := .None, tx := tx })))) = ok udpArenas.rows :=
      thenOk closed (thenOk clear (congrArg ok restore))
    rw [Udp.new_loop]
    simp only [within, ↓reduceIte]
    exact thenOk (udp_row_mut idx valid) (thenOk resetRow (thenOk advance after))
  exact step _ _ (Or.inl rfl) (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
    (step _ _ (Or.inr rfl) (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl) done)

private theorem empty_any_ip : udpMem.AddressListInst.any_ip emptyAddresses = ok false := by
  change memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList.any_ip
    (Array.Insts.CoreConvertAsRefSlice U32 4#usize)
    (Array.Insts.CoreConvertAsRefSlice U128 4#usize) emptyAddresses = ok false
  unfold memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList.any_ip
    emptyAddresses memory.AddressesArrayU324ArrayU1284.NONE
  rfl

private theorem no_addresses_read :
    UdpEffect.ReadsAs udpMem.AddressListInst emptyAddresses
      ⟨emptyAddresses.v4.to_slice, emptyAddresses.v6.to_slice, false⟩ :=
  ⟨rfl, rfl, empty_any_ip⟩

private theorem owned_udp_constructor (key : Array U8 32#usize) :
    ∃ udp, Udp.new udpMem udpCfg (udpHost key) udpArenas = ok (some udp) ∧
      udpRows.count udp.rows = ok 2#usize ∧ udp.rows = udpArenas.rows ∧
      udp.source4 = 0#u32 ∧ udp.source6 = 0#u128 ∧
      udp.send_error = none ∧ udp.deferred_at = core.num.U64.MAX ∧ udp.addresses = emptyAddresses := by
  have noGroups : any_group udpMem.AddressListInst emptyAddresses = ok false := by
    rw [UdpEffect.any_group_eq no_addresses_read]
    unfold UdpEffect.anyGroupOf emptyAddresses fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
    simp [Array.val_to_slice, Array.repeat_val, UdpEffect.isGroup4, UdpEffect.isGroup6]
    decide
  have source : source4_of udpMem.AddressListInst 0#u32 emptyAddresses = ok 0#u32 := by
    rw [UdpEffect.source4_of_eq no_addresses_read]
    unfold UdpEffect.source4Of emptyAddresses fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
    simp [Array.val_to_slice, Array.repeat_val, UdpEffect.source4Test]
  have layout : memory.layout udpCfg = ok udpLayout := by
    unfold memory.layout
    change (do
      let slots ← (2#usize : Usize) * 2#usize
      let entries ← slots * 2#usize
      let bytes ← slots * 1452#usize
      ok (memory.Layout.mk 2#usize 2#usize 1452#usize entries bytes)) = ok udpLayout
    refine thenOk (usize_mul 2#usize 2#usize 4#usize (by decide)) ?_
    refine thenOk (usize_mul 4#usize 2#usize 8#usize (by decide)) ?_
    exact thenOk (usize_mul 4#usize 1452#usize 5808#usize (by decide)) rfl
  have boot : BootstrapMode.configured udpMem = ok ⟨.Off, ()⟩ := by
    unfold BootstrapMode.configured
    exact thenOk (a := .Off) rfl rfl
  unfold Udp.new
  simp only [udpCfg, udpHost, memory.HostConfig.ZERO, MIN_RECEIVE_BUFFER, UdpEffect.group4_eq, UdpEffect.group6_eq,
    show (2#usize : Usize) ≠ 0#usize by decide, show ¬ (1452#usize : Usize) < 1452#usize by decide,
    decide_false, bne_self_eq_false, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    Std.bind_ok]
  change (∃ udp, (do
    let b ← any_group udpMem.AddressListInst emptyAddresses
    let b1 ← udpMem.AddressListInst.any_ip emptyAddresses
    if b || b1 then ok none else _) = ok (some udp) ∧ _)
  simp only [noGroups, empty_any_ip, Std.bind_ok, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have layoutCfg : memory.layout { sockets := 2#usize, entries := 2#usize, payload_bytes := 1452#usize } =
      ok udpLayout := layout
  rw [layoutCfg, Std.bind_ok, udp_count, Std.bind_ok]
  have notShort : ¬ (2#usize : Usize) < udpLayout.rows := by decide
  simp only [notShort, ↓reduceIte, udp_queues_fit, udp_reset, Std.bind_ok, boot]
  change (∃ udp, (do let i ← source4_of udpMem.AddressListInst 0#u32 emptyAddresses; _) = ok (some udp) ∧ _)
  rw [source, Std.bind_ok]
  exact ⟨_, rfl, udp_count, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Udp

private def tcpEntries : alloc.vec.Vec sockets.TcpEntry :=
  vecOf [sockets.TcpEntry.EMPTY] (by scalar_tac)

private def udpEntries : alloc.vec.Vec sockets.UdpEntry :=
  vecOf [sockets.UdpEntry.EMPTY, sockets.UdpEntry.EMPTY] (by scalar_tac)

private def socketCapacities : sockets.Capacities :=
  ⟨8192#usize, 8192#usize, 2#usize, 1452#usize⟩

private theorem entries_update {α : Type} (s : Slice α) (i : Usize) (entry : α)
    (within : i.val < s.length) (same : s.val.set i.val entry = s.val) :
    Slice.update s i entry = ok s := by
  obtain ⟨updated, run, value⟩ := StackDifftest.ok_of_spec (Slice.update_spec s i entry within)
  have equal : updated = s := by
    rw [value]
    apply Slice.ext
    rwa [Slice.set_val_eq]
  rwa [equal] at run

private theorem tcp_entries :
    sockets.tcp.TcpSockets.entries_match_loop 1#usize tcpEntries.slice 0#usize = ok tcpEntries.slice := by
  rw [sockets.tcp.TcpSockets.entries_match_loop]
  simp only [show (0#usize : Usize) < 1#usize by decide, ↓reduceIte,
    entries_update tcpEntries.slice 0#usize sockets.TcpEntry.EMPTY (by decide) rfl,
    Std.bind_ok, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl]
  rw [sockets.tcp.TcpSockets.entries_match_loop]
  simp

private theorem udp_entries :
    sockets.udp.UdpSockets.entries_match_loop 2#usize udpEntries.slice 0#usize = ok udpEntries.slice := by
  have one : sockets.udp.UdpSockets.entries_match_loop 2#usize udpEntries.slice 1#usize =
      ok udpEntries.slice := by
    rw [sockets.udp.UdpSockets.entries_match_loop]
    simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte,
      entries_update udpEntries.slice 1#usize sockets.UdpEntry.EMPTY (by decide) rfl,
      Std.bind_ok, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl]
    rw [sockets.udp.UdpSockets.entries_match_loop]
    simp
  rw [sockets.udp.UdpSockets.entries_match_loop]
  simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte,
    entries_update udpEntries.slice 0#usize sockets.UdpEntry.EMPTY (by decide) rfl,
    Std.bind_ok, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, one]

private theorem small_row_u32 (n : Usize) (small : n = 1#usize ∨ n = 2#usize) :
    sockets.row_u32 n = ok (some (UScalar.cast .U32 n)) := by
  unfold sockets.row_u32
  simp [lift]
  rcases small with rfl | rfl <;> decide

private abbrev OwnedTcpSockets :=
  sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry)
    (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec Row) (alloc.vec.Vec fictionet_layer_tcp.Owed)

private abbrev OwnedUdpSockets :=
  sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec UdpRow) UdpAddresses

theorem owned_tcp_rows (tcp : OwnedTcpSockets)
    (count : tcpRows.count tcp.host.rows = ok 1#usize) :
    sockets.tcp.TcpSockets.rows vecTcpSocketsMemory tcp = ok 1#usize :=
  thenOk (a := tcp.host.rows) rfl count

private theorem owned_tcp_match (tcp : OwnedTcpSockets) (entries : tcp.entries = tcpEntries)
    (count : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory tcp = ok 1#usize) :
    sockets.tcp.TcpSockets.entries_match vecTcpSocketsMemory tcp = ok (true, tcp) := by
  unfold sockets.tcp.TcpSockets.entries_match
  apply thenOk count
  have write : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut tcp.entries =
      ok (tcpEntries.slice, alloc.vec.Vec.mk) := by rw [entries]; rfl
  apply thenOk write
  change (if tcpEntries.slice.len != 1#usize then _ else _) = _
  have length : tcpEntries.slice.len = 1#usize := rfl
  rw [length]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply thenOk tcp_entries
  cases tcp
  congr
  exact entries.symm

private theorem owned_udp_match (udp : OwnedUdpSockets) (entries : udp.entries = udpEntries)
    (count : sockets.udp.UdpSockets.rows (vecUdpSocketsMemory .Off) udp = ok 2#usize) :
    sockets.udp.UdpSockets.entries_match (vecUdpSocketsMemory .Off) udp = ok (true, udp) := by
  unfold sockets.udp.UdpSockets.entries_match
  apply thenOk count
  have write : (vecUdpSocketsMemory .Off).coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut udp.entries =
      ok (udpEntries.slice, alloc.vec.Vec.mk) := by rw [entries]; rfl
  apply thenOk write
  change (if udpEntries.slice.len != 2#usize then _ else _) = _
  have length : udpEntries.slice.len = 2#usize := rfl
  rw [length]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply thenOk udp_entries
  cases udp
  congr
  exact entries.symm

private theorem owned_socket_new (id : U32) (tcp : AppVecTcpHost) (udp : AppVecUdpState)
    (tcpCount : tcpRows.count tcp.rows = ok 1#usize) (udpCount : udpRows.count udp.rows = ok 2#usize)
    (tcpFree : fictionet_layer_tcp.stream.Tcp.in_use vecTcpMemory tcp = ok false)
    (udpFree : fictionet_layer_udp.Udp.in_use udpMem udp = ok false) :
    ∃ ss : AppVecSockets,
      sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        id (tcp, tcpEntries) (udp, udpEntries) socketCapacities = ok (.Ok ss) ∧
      ss.tcp.count = 0#usize ∧ ss.udp.count = 0#usize ∧
      sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss.tcp = ok 1#usize ∧
      sockets.udp.UdpSockets.rows (vecUdpSocketsMemory .Off) ss.udp = ok 2#usize ∧
      ss.udp.set = id ∧
      ss.udp.entries.slice.val = [sockets.UdpEntry.EMPTY, sockets.UdpEntry.EMPTY] ∧
      ss.udp.udp = udp ∧ ss.udp.payload4_max = core.num.Usize.MAX ∧
      ss.tcp.host = tcp ∧ ss.config_gen = 0#u64 ∧ ss.tcp.pending = false ∧ ss.tcp.room_given = false := by
  let t : OwnedTcpSockets := {
    set := id, host := tcp, entries := tcpEntries, count := 0#usize,
    receive_bytes := socketCapacities.tcp_receive, send_bytes := socketCapacities.tcp_send,
    now := 0#u64, due_at := core.num.U64.MAX, input := false, touched := false, called := false,
    reported := false, pending := false, epoch := 0#u64, room_given := false }
  let u : OwnedUdpSockets := {
    set := id, udp, entries := udpEntries, count := 0#usize,
    queue_entries := socketCapacities.udp_entries, queue_bytes := socketCapacities.udp_payload,
    payload4_max := core.num.Usize.MAX, payload6_max := core.num.Usize.MAX }
  let ss : AppVecSockets := {
    tcp := t, udp := u, config_gen := 0#u64, arrived_changed := false, udp_quiet := false }
  have tcpNew : sockets.tcp.TcpSockets.new vecTcpSocketsMemory id tcp tcpEntries
      socketCapacities.tcp_receive socketCapacities.tcp_send = ok t := rfl
  have udpNew : sockets.udp.UdpSockets.new (vecUdpSocketsMemory .Off) id udp udpEntries
      socketCapacities.udp_entries socketCapacities.udp_payload = ok u := rfl
  have tcpRowsCall := owned_tcp_rows t tcpCount
  have udpRowsCall : sockets.udp.UdpSockets.rows (vecUdpSocketsMemory .Off) u = ok 2#usize := udpCount
  refine ⟨ss, ?_, rfl, rfl, tcpRowsCall, udpRowsCall, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact StackEffect.socketSet_new_ok_iff.mpr ⟨t, u, t, u, _, _, _, _, tcpNew, udpNew,
    owned_tcp_match t rfl tcpRowsCall, owned_udp_match u rfl udpRowsCall, tcpRowsCall, small_row_u32 1#usize (Or.inl rfl),
    udpRowsCall, small_row_u32 2#usize (Or.inr rfl), tcpFree, udpFree, rfl⟩

/-- A fresh owned socket set has no deferred sends, pending UDP send error, or
configuration generation installed by a poll. -/
structure OwnedSocketIdle (ss : AppVecSockets) : Prop where
  tcpDeferred : ss.tcp.host.deferred_mask = 0#u8
  tcpReports : ss.tcp.host.reports_owed = false
  udpDeferred : ss.udp.udp.deferred_at = core.num.U64.MAX
  udpError : ss.udp.udp.send_error = none
  generation : ss.config_gen = 0#u64
  tcpIdle : OwnedTcpIdle ss.tcp.host
  tcpFacade : ss.tcp.pending = false ∧ ss.tcp.room_given = false
/-- Construction of the owned socket set from the standard TCP and UDP
allocations, including the TCP device MTU and the initial row counts. -/
def StandardOwnedSocketStart (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (mtu : U32) (ss : AppVecSockets) : Prop :=
  ∃ row, ∃ tcp sized : AppVecTcpHost, ∃ udp : AppVecUdpState,
    fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg { rows := oneRow row, owed := owed } tcpKey =
      ok (some tcp) ∧
    TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp tcp none ∧
    fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp mtu = ok sized ∧
    fictionet_layer_udp.Udp.new udpMem udpCfg (udpHost udpKey) udpArenas = ok (some udp) ∧
    sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      id (sized, tcpEntries) (udp, udpEntries) socketCapacities = ok (.Ok ss) ∧
    ss.tcp.count = 0#usize ∧ ss.udp.count = 0#usize ∧
    sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss.tcp = ok 1#usize ∧
    sockets.udp.UdpSockets.rows (vecUdpSocketsMemory .Off) ss.udp = ok 2#usize ∧
    ss.udp.set = id ∧
    ss.udp.entries.slice.val = [sockets.UdpEntry.EMPTY, sockets.UdpEntry.EMPTY] ∧
    ss.udp.udp.rows = udpArenas.rows ∧ ss.udp.udp.source4 = 0#u32 ∧
    ss.udp.udp.source6 = 0#u128 ∧ ss.udp.payload4_max = core.num.Usize.MAX ∧ OwnedSocketIdle ss

/-- The standard owned allocations construct a socket set at the given TCP device MTU. -/
theorem standard_owned_socket_constructor_at_mtu (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (mtu : U32) : ∃ ss, StandardOwnedSocketStart id tcpKey udpKey mtu ss := by
  obtain ⟨row, tcp, makeTcp, tcpCount, tcpIdle, tcpReports⟩ := owned_tcp_constructor tcpKey
  obtain ⟨udp, makeUdp, udpCount, nativeRows, source4, source6, udpError, udpDeferred, _⟩ :=
    owned_udp_constructor udpKey
  let sized : AppVecTcpHost := { tcp with device_mtu := mtu }
  have sizeCall : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp mtu =
      ok sized := rfl
  obtain ⟨ss, made, noTcp, noUdp, tcpRowsRead, udpRowsRead, setId, freeEntries, nativeUdp, payload4Max,
    nativeTcp, generation, pending, room⟩ :=
    owned_socket_new id sized udp tcpCount udpCount
      ((TcpLayerTopStart.set_device_mtu_in_use vecTcpMemory tcp mtu).trans
        (TcpLayerTopStart.tcp_new_not_in_use vecTcpMemory vecTcpStorageLaws.rows makeTcp))
      (UdpLayerTop.udp_new_not_in_use (vecUdpMemory .Off) (vecUdpStorageLaws .Off).rows makeUdp)
  exact ⟨ss, row, tcp, sized, udp, makeTcp, rfl, sizeCall, makeUdp, made,
    noTcp, noUdp, tcpRowsRead, udpRowsRead, setId, freeEntries,
    nativeUdp ▸ nativeRows, nativeUdp ▸ source4, nativeUdp ▸ source6, payload4Max,
    ⟨nativeTcp ▸ (show sized.deferred_mask = 0#u8 from tcpIdle.deferred),
      nativeTcp ▸ (show sized.reports_owed = false from tcpReports),
      nativeUdp ▸ udpDeferred, nativeUdp ▸ udpError, generation,
      nativeTcp ▸ (show OwnedTcpIdle sized from ⟨tcpIdle.row, tcpIdle.count, tcpIdle.owed, tcpIdle.deferred, tcpIdle.prepared⟩), ⟨pending, room⟩⟩⟩

/-- The standard owned TCP and UDP allocations construct a socket set at MTU 1500. -/
theorem standard_owned_socket_constructor (id : U32) (tcpKey udpKey : Array U8 32#usize) :
    ∃ ss, StandardOwnedSocketStart id tcpKey udpKey 1500#u32 ss :=
  standard_owned_socket_constructor_at_mtu id tcpKey udpKey 1500#u32

/-- The cookie-free standard owned builder passes the fresh transports directly
to the socket-set constructor. TCP and UDP have their original unsynced state. -/
def StandardOwnedSocketStartBeforeSync (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (ss : AppVecSockets) : Prop :=
  ∃ (row : Row) (tcp : AppVecTcpHost) (udp : AppVecUdpState),
    fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg { rows := oneRow row, owed := owed } tcpKey =
      ok (some tcp) ∧
    fictionet_layer_udp.Udp.new udpMem udpCfg (udpHost udpKey) udpArenas = ok (some udp) ∧
    sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      id (tcp, tcpEntries) (udp, udpEntries) socketCapacities = ok (.Ok ss) ∧
    ss.tcp.host = tcp ∧ ss.udp.udp = udp ∧ tcp.device_mtu = 0#u32 ∧
    udp.source4 = 0#u32 ∧ udp.source6 = 0#u128 ∧ udp.addresses = emptyAddresses ∧
    ss.udp.payload4_max = core.num.Usize.MAX ∧ ss.udp.payload6_max = core.num.Usize.MAX ∧
    ss.tcp.count = 0#usize ∧ ss.udp.count = 0#usize ∧ OwnedSocketIdle ss

/-- Installing zero as the device MTU on a fresh TCP host leaves the host
identical to the value passed directly to the socket-set constructor. -/
theorem StandardOwnedSocketStart.before_sync {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {ss : AppVecSockets} (start : StandardOwnedSocketStart id tcpKey udpKey 0#u32 ss) :
    StandardOwnedSocketStartBeforeSync id tcpKey udpKey ss := by
  obtain ⟨row, tcp, sized, udp, makeTcp, _, sizeCall, makeUdp, made, _, _, _, _, _, _, _,
    source4, source6, _, idle⟩ := start
  obtain ⟨_, _, _, _, mtu, _⟩ := TcpLayerTopStart.tcp_new_inv_keyed_with_planning_flight
    vecTcpMemory vecTcpStorageLaws.buf vecTcpStorageLaws.runs vecTcpStorageLaws.rows
    vecTcpStorageLaws.owed tcpCfg _ tcpKey tcp makeTcp none 0#u32 (Or.inl rfl)
  have same : { tcp with device_mtu := 0#u32 } = tcp := by rw [← mtu]
  have put := Library.ok_inj sizeCall
  change { tcp with device_mtu := 0#u32 } = sized at put
  rw [same] at put
  subst sized
  have fields := socket_set_new_fields made
  obtain ⟨initial, other, _, _, _, _, _, _, addresses⟩ := owned_udp_constructor udpKey
  have udpEq : udp = initial := Option.some.inj (Library.ok_inj (makeUdp.symm.trans other))
  exact ⟨row, tcp, udp, makeTcp, makeUdp, made, fields.tcpHostEq, fields.udpLayerEq,
    mtu, fields.udpLayerEq ▸ source4, fields.udpLayerEq ▸ source6, udpEq ▸ addresses,
    fields.udpPayload4Max, fields.udpPayload6Max, fields.tcpCount, fields.udpCount, idle⟩

theorem standard_owned_socket_constructor_before_sync (id : U32) (tcpKey udpKey : Array U8 32#usize) :
    ∃ ss, StandardOwnedSocketStartBeforeSync id tcpKey udpKey ss := by
  obtain ⟨ss, start⟩ := standard_owned_socket_constructor_at_mtu id tcpKey udpKey 0#u32
  exact ⟨ss, start.before_sync⟩

/-- The standard interface and owned socket set both construct successfully under
the same device MTU, with the interface's capability and address checks explicit. -/
theorem standard_owned_interface_and_sockets
    {D : Type} (driver : device.Device D) (dev : D)
    (address : Option (Array U8 6#usize)) (sources : fictionet_layer_link.Sources)
    (ports : entropy.PortSource) (now : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    {caps : device.DeviceCapabilities} {medium : fictionet_layer_link.Medium} {mac : Array U8 6#usize}
    (capabilities : driver.capabilities dev = ok caps)
    (linkConfig : iface.link_of caps address = ok (medium, mac, 1500#usize))
    (valid : LinkEffect.isInvalidEthAddress medium mac = false) :
    ∃ (s : iface.InterfaceOf 7172#usize 6000#usize) (ss : AppVecSockets),
      iface.InterfaceOf.new 7172#usize 6000#usize driver address sources ports dev now =
        ok (some s, dev) ∧ s.cx.device_ip_mtu = 1500#u32 ∧
      StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss := by
  obtain ⟨s, makesInterface, mtu⟩ :=
    standard_interface_constructor driver dev address sources ports now capabilities linkConfig valid
  obtain ⟨ss, makesSockets⟩ := standard_owned_socket_constructor id tcpKey udpKey
  exact ⟨s, ss, makesInterface, mtu, mtu ▸ makesSockets⟩

/-- The two initialized native UDP rows have empty queues and no local port.
The initial implicit source in either family is unspecified. -/
theorem standard_owned_udp_initial_rows {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss : AppVecSockets}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss) :
    ∃ row, ss.udp.udp.rows.slice.val = [row, row] ∧ row.port = 0#u16 ∧
      row.rx.len = 0#usize ∧ row.tx.len = 0#usize ∧
      row.tx.start = 0#usize ∧ row.tx.tail = 0#usize ∧
      row.tx.meta.slice.length = 2 ∧ row.tx.payload.slice.length = 1452 ∧
      ss.udp.udp.source4 = 0#u32 ∧ ss.udp.udp.source6 = 0#u128 ∧
      ss.udp.payload4_max = core.num.Usize.MAX ∧ row.rx = row.tx := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rows, source4, source6, payload4Max, _⟩ := start
  have payloadSize : emptyUdpRow.tx.payload.slice.length = 1452 := by
    have length := vecOf_length (List.replicate 1452 0#u8) (by rw [List.length_replicate]; scalar_tac)
    simpa only [emptyUdpRow, queue, List.length_replicate] using length
  exact ⟨emptyUdpRow, by rw [rows]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, payloadSize,
    source4, source6, payload4Max, rfl⟩

#print axioms standard_owned_udp_initial_rows
#print axioms StandardOwnedSocketStart
#print axioms standard_owned_socket_constructor
#print axioms standard_owned_socket_constructor_before_sync
#print axioms standard_owned_interface_and_sockets

end StackGlue.Poll
