import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage
import TcpLayer.Top.Calls.ClosedWithFlight
import TcpLayer.Top.Calls.DefaultConfig
import TcpLayer.Top.Calls.RowFitsRead
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Effect.Flight.Clear
import TcpLayer.Effect.Output.ShiftFor
import StackProofs.Top.Glue.PollRowsReadInjectiveVec
import UdpLayer.Top.NewOnClosed

/-! # Owned two-row TCP and UDP arena constructors for bare-IP loopback tests

Constructs a two-connection owned `Vec` `Tcp` host (`8192`-byte RX/TX ring
buffers, `8`-run early/SACK tables, `4` owed-reset slots) and a matching
two-socket owned `Vec` `Udp` state with zero caller setup premises. -/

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

private theorem vec_read {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α).as_ref v = ok v.slice := rfl

private theorem vec_write {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α).as_mut v = ok (v.slice, alloc.vec.Vec.mk) := rfl

private abbrev vectorRows (α : Type) : layer.Rows (alloc.vec.Vec α) α :=
  layer.Rows.Blanket (alloc.vec.Vec.Insts.CoreConvertAsRefSlice α)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice α)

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
  exact thenOk rfl rfl

private theorem vector_count {α : Type} (v : alloc.vec.Vec α) :
    (vectorRows α).count v = ok v.slice.len :=
  thenOk (vec_read _) rfl

/-- Concrete owned TCP row type used by the bare-IP loopback exchange witness. -/
abbrev LoopbackTcpRow :=
  fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)

/-- Two-connection TCP configuration using standard 8192-byte ring buffers,
8-run reassembly and SACK tables, and 4 owed-reset slots. -/
def loopbackTcpConfig : fictionet_layer_tcp.memory.Config :=
  { TcpLayerTopStart.defaultConfig with connections := 2#usize }

/-- Two-socket UDP configuration matching the owned socket set fixture. -/
def loopbackUdpConfig : fictionet_layer_udp.memory.Config :=
  ⟨2#usize, 2#usize, 1452#usize⟩

/-- Two-row `Vec` helper for TCP connection tables. -/
def loopbackTwoTcpRows (r0 r1 : LoopbackTcpRow) : alloc.vec.Vec LoopbackTcpRow :=
  vecOf [r0, r1] (by scalar_tac)

/-- Exact length of `loopbackTwoTcpRows`. -/
theorem loopbackTwoTcpRows_len (r0 r1 : LoopbackTcpRow) :
    (loopbackTwoTcpRows r0 r1).slice.len = 2#usize :=
  UScalar.eq_of_val_eq (vecOf_len [r0, r1] _)

/-- Standard 8192-byte zeroed TCP ring storage. -/
def loopbackTcpBuf : alloc.vec.Vec U8 :=
  vecOf (List.replicate 8192 0#u8) (by rw [List.length_replicate]; scalar_tac)

/-- Standard 8-entry TCP run table storage. -/
def loopbackTcpRuns : alloc.vec.Vec fictionet_layer_tcp.assemble.Run :=
  vecOf (List.replicate 8 fictionet_layer_tcp.assemble.Run.EMPTY)
    (by rw [List.length_replicate]; scalar_tac)

/-- Standard 4-slot TCP owed-reset ring storage. -/
def loopbackTcpOwed : alloc.vec.Vec fictionet_layer_tcp.Owed :=
  vecOf (List.replicate 4 fictionet_layer_tcp.NO_RESET) (by rw [List.length_replicate]; scalar_tac)

/-- Standard two-row UDP host configuration keyed by `key`. -/
def loopbackUdpHostCfg (key : Array U8 32#usize) : fictionet_layer_udp.memory.HostConfig :=
  { fictionet_layer_udp.memory.HostConfig.ZERO with ephemeral_key := key }

private def loopbackUdpQueue :
    fictionet_layer_udp.Queue (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8) :=
  { «meta» := vecOf [fictionet_layer_udp.Meta.EMPTY, fictionet_layer_udp.Meta.EMPTY] (by scalar_tac),
    payload := vecOf (List.replicate 1452 0#u8) (by rw [List.length_replicate]; scalar_tac),
    start := 0#usize, len := 0#usize, tail := 0#usize }

private def loopbackEmptyUdpRow :
    fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8) :=
  { port := 0#u16, deferred := false, wait_v6 := .None, address := none,
    checked4 := .Unchecked, checked6 := .Unchecked, remote := none,
    bootstrap := .Off, rx := loopbackUdpQueue, tx := loopbackUdpQueue }

/-- Two-row owned UDP arena storage with empty address list. -/
def loopbackUdpArenas : AppVecUdpArenas :=
  { rows := vecOf [loopbackEmptyUdpRow, loopbackEmptyUdpRow] (by scalar_tac),
    addresses := fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE }

section TwoRowTcp

open fictionet_layer_tcp

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private def tcpSentRuns : alloc.vec.Vec assemble.Run :=
  vecOf (List.replicate 120 assemble.Run.EMPTY) (by rw [List.length_replicate]; scalar_tac)

private theorem tcpBuf_size : loopbackTcpBuf.slice.len = 8192#usize := by
  apply UScalar.eq_of_val_eq
  unfold loopbackTcpBuf
  rw [vecOf_len, List.length_replicate]
  rfl

private theorem tcpRuns_size : loopbackTcpRuns.slice.len = 8#usize := by
  apply UScalar.eq_of_val_eq
  unfold loopbackTcpRuns
  rw [vecOf_len, List.length_replicate]
  rfl

private theorem tcpBuf_read :
    (do let slice ← bRef.as_ref loopbackTcpBuf; ok slice.len) = ok 8192#usize :=
  thenOk (vec_read loopbackTcpBuf) (congrArg ok tcpBuf_size)

private theorem tcpRuns_read :
    (do let slice ← eRef.as_ref loopbackTcpRuns; ok slice.len) = ok 8#usize :=
  thenOk (vec_read loopbackTcpRuns) (congrArg ok tcpRuns_size)

private theorem initial_closed_row :
    ∃ row : LoopbackTcpRow,
      conn.Conn.closed_with_flight bRef bMut eRef eMut loopbackTcpBuf loopbackTcpBuf
        loopbackTcpRuns loopbackTcpRuns tcpSentRuns = ok row ∧
      ring.Ring.capacity bRef bMut row.recv_buffer = ok 8192#usize ∧
      ring.Ring.capacity bRef bMut row.send_buffer = ok 8192#usize ∧
      assemble.Runs.capacity eRef eMut row.early = ok 8#usize ∧
      assemble.Runs.capacity eRef eMut row.sacked = ok 8#usize ∧
      row.recv_buffer.storage = loopbackTcpBuf ∧
      row.send_buffer.storage = loopbackTcpBuf ∧
      row.early.rows = loopbackTcpRuns ∧
      row.sacked.rows = loopbackTcpRuns := by
  obtain ⟨row, made, on⟩ := TcpEffect.closed_with_flight_on bRef bMut eRef eMut loopbackTcpBuf loopbackTcpBuf
    loopbackTcpRuns loopbackTcpRuns tcpSentRuns
  exact ⟨row, made, by rw [on.receive]; exact tcpBuf_read, by rw [on.send]; exact tcpBuf_read,
    by rw [on.early]; exact tcpRuns_read, by rw [on.sacked]; exact tcpRuns_read,
    by rw [on.receive], by rw [on.send], by rw [on.early], by rw [on.sacked]⟩

private theorem row_count_two (r0 r1 : LoopbackTcpRow) :
    tcpRows.count (loopbackTwoTcpRows r0 r1) = ok 2#usize := by
  change (do
    let entries ← (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref
      (loopbackTwoTcpRows r0 r1)
    ok entries.len) = _
  exact thenOk (vec_read _) (congrArg ok (UScalar.eq_of_val_eq (vecOf_len [r0, r1] _)))

private theorem reset_closed_row_facts (row : LoopbackTcpRow)
    (rxBuf : row.recv_buffer.storage = loopbackTcpBuf)
    (txBuf : row.send_buffer.storage = loopbackTcpBuf)
    (earlyRuns : row.early.rows = loopbackTcpRuns)
    (sackRuns : row.sacked.rows = loopbackTcpRuns) :
    ∃ next : LoopbackTcpRow,
      conn.Conn.reset_closed_in_place bRef bMut eRef eMut row = ok next ∧
      next.incarnation.state = .Closed ∧
      next.reports.pending = false ∧
      next.reset = .None ∧
      next.orphaned = false ∧
      next.owes = false ∧
      next.changed = false ∧
      next.generation = 0#u64 ∧
      next.now = 0#u64 ∧
      next.recv_buffer.len = 0#usize ∧
      next.recv_buffer.storage = loopbackTcpBuf ∧
      next.send_buffer.storage = loopbackTcpBuf ∧
      next.early.rows = loopbackTcpRuns ∧
      next.sacked.rows = loopbackTcpRuns ∧
      next.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT ∧
      next.incarnation.resend = .No ∧
      next.send_buffer.start = 0#usize ∧
      next.send_buffer.len = 0#usize ∧
      next.incarnation.timers.wake = seq.FAR ∧ next.incarnation.cold_mask = 0#u8 := by
  have hiw : congestion.initial_window conn.DEFAULT_MSS_V4 = ok 2144#u64 := by
    rw [conn.DEFAULT_MSS_V4_eq]
    unfold congestion.initial_window
    rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    rfl
  have hcg := TcpEffect.Congestion.new_of_iw hiw
  let rtoVal : U128 := UScalar.cast .U128 fictionet_core.rtt.TcpConfig.DEFAULT.initial_rto
  have hrtt : fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT =
      ok { estimate := none, rto := rtoVal, backoffs := 0#u8, short_syn_timeout := false } := by
    unfold fictionet_core.rtt.Tcp.new
    simp [lift, rtoVal]
  have hPendEmpty : conn.Reports.EMPTY.pending = false := by unfold conn.Reports.EMPTY; rfl
  simp only [conn.Conn.reset_closed_in_place_eq, conn.Incarnation.EMPTY_eq, hcg, hrtt, Std.bind_ok,
    TcpEffect.ring_clear_eq, TcpEffect.runs_clear_eq, TcpEffect.flight_clear_eq]
  exact ⟨_, rfl, rfl, hPendEmpty, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rxBuf, txBuf, earlyRuns,
    sackRuns, rfl, rfl, rfl, rfl, by simp [conn.Timers.NONE_eq], rfl⟩

private theorem tcp_reset_two (row next : LoopbackTcpRow)
    (hReset : conn.Conn.reset_closed_in_place bRef bMut eRef eMut row = ok next) :
    memory.reset_rows bRef bMut eRef eMut tcpRows (loopbackTwoTcpRows row row) =
      ok (loopbackTwoTcpRows next next) := by
  have mut0 : tcpRows.row_mut (loopbackTwoTcpRows row row) 0#usize =
      ok (some row, fun x => alloc.vec.Vec.mk ((loopbackTwoTcpRows row row).slice.set_opt 0#usize x)) :=
    vector_row_mut (loopbackTwoTcpRows row row) 0#usize
  have mut1 : tcpRows.row_mut (loopbackTwoTcpRows next row) 1#usize =
      ok (some row, fun x => alloc.vec.Vec.mk ((loopbackTwoTcpRows next row).slice.set_opt 1#usize x)) :=
    vector_row_mut (loopbackTwoTcpRows next row) 1#usize
  have rep0 : alloc.vec.Vec.mk ((loopbackTwoTcpRows row row).slice.set_opt 0#usize (some next)) =
      loopbackTwoTcpRows next row := rfl
  have rep1 : alloc.vec.Vec.mk ((loopbackTwoTcpRows next row).slice.set_opt 1#usize (some next)) =
      loopbackTwoTcpRows next next := rfl
  unfold memory.reset_rows
  rw [row_count_two, Std.bind_ok, memory.reset_rows_loop]
  simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte]
  refine thenOk mut0 ?_
  have step0 : (do
      let fresh ← conn.Conn.reset_closed_in_place bRef bMut eRef eMut row
      ok (alloc.vec.Vec.mk ((loopbackTwoTcpRows row row).slice.set_opt 0#usize (some fresh)))) =
      ok (loopbackTwoTcpRows next row) :=
    thenOk hReset (congrArg ok rep0)
  refine thenOk step0 ?_
  rw [StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok, memory.reset_rows_loop]
  simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte]
  refine thenOk mut1 ?_
  have step1 : (do
      let fresh ← conn.Conn.reset_closed_in_place bRef bMut eRef eMut row
      ok (alloc.vec.Vec.mk ((loopbackTwoTcpRows next row).slice.set_opt 1#usize (some fresh)))) =
      ok (loopbackTwoTcpRows next next) :=
    thenOk hReset (congrArg ok rep1)
  refine thenOk step1 ?_
  rw [StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok, memory.reset_rows_loop]
  simp

private theorem tcp_layout_fits_two (row : LoopbackTcpRow)
    (rx : ring.Ring.capacity bRef bMut row.recv_buffer = ok 8192#usize)
    (tx : ring.Ring.capacity bRef bMut row.send_buffer = ok 8192#usize)
    (early : assemble.Runs.capacity eRef eMut row.early = ok 8#usize)
    (sacked : assemble.Runs.capacity eRef eMut row.sacked = ok 8#usize) :
    memory.buffers_fit bRef bMut eRef eMut tcpRows (loopbackTwoTcpRows row row)
      (TcpEffect.layoutOf loopbackTcpConfig) = ok true := by
  have fits : memory.row_fits bRef bMut eRef eMut row (TcpEffect.layoutOf loopbackTcpConfig) =
      ok true :=
    TcpTop.row_fits_of_capacities rx tx early sacked (by decide) (by decide)
  unfold memory.buffers_fit
  rw [row_count_two, Std.bind_ok, memory.buffers_fit_loop]
  simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte]
  refine thenOk (vector_row (loopbackTwoTcpRows row row) 0#usize) ?_
  refine thenOk fits ?_
  simp only [↓reduceIte, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok]
  rw [memory.buffers_fit_loop]
  simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte]
  refine thenOk (vector_row (loopbackTwoTcpRows row row) 1#usize) ?_
  refine thenOk fits ?_
  simp only [↓reduceIte, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok]
  rw [memory.buffers_fit_loop]
  simp

/-- Constructive two-row owned `Vec` TCP host constructor with exact initial
host and row readbacks. -/
theorem owned_tcp_two_row_constructor_and_mask (key : Array U8 32#usize) :
    ∃ (row closedRow : LoopbackTcpRow) (tcp : AppVecTcpHost),
      Tcp.new vecTcpMemory loopbackTcpConfig
        { rows := loopbackTwoTcpRows row row, owed := loopbackTcpOwed } key = ok (some tcp) ∧
      tcpRows.count tcp.rows = ok 2#usize ∧
      tcp.rows = loopbackTwoTcpRows closedRow closedRow ∧
      tcp.generation = 0#u64 ∧
      tcp.clock = 0#u64 ∧
      tcp.owed_len = 0#usize ∧
      tcp.prepared = .Nothing ∧
      tcp.turn = 0#usize ∧
      tcp.key = key ∧
      tcp.cookies = none ∧
      tcp.deferred_mask = 0#u8 ∧
      tcp.reports_owed = false ∧
      closedRow.incarnation.state = .Closed ∧
      closedRow.reports.pending = false ∧
      closedRow.reset = .None ∧
      closedRow.orphaned = false ∧
      closedRow.owes = false ∧
      closedRow.changed = false ∧
      closedRow.generation = 0#u64 ∧
      closedRow.now = 0#u64 ∧
      closedRow.recv_buffer.len = 0#usize ∧
      closedRow.recv_buffer.storage = loopbackTcpBuf ∧
      closedRow.send_buffer.storage = loopbackTcpBuf ∧
      closedRow.early.rows = loopbackTcpRuns ∧
      closedRow.sacked.rows = loopbackTcpRuns ∧
      closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT ∧
      closedRow.incarnation.resend = .No ∧
      closedRow.incarnation.cold_mask = 0#u8 := by
  obtain ⟨row, _, rx, tx, early, sacked, hRx0, hTx0, hEa0, hSk0⟩ := initial_closed_row
  obtain ⟨next, hReset, hSt, hPend, hRst, hOrph, hOwes, hChg, hGen, hNow, hRxLen, hRxB, hTxB, hEaR, hSkR, hNextRtt, hResend, _, _, _, hMask⟩ :=
    reset_closed_row_facts row hRx0 hTx0 hEa0 hSk0
  have half : (8192#usize : Usize) ≤ TcpEffect.maxHalf := by
    change 8192 ≤ TcpEffect.maxHalf.val
    rw [TcpEffect.maxHalf_val]
    scalar_tac
  have owedHalf : (4#usize : Usize) ≤ TcpEffect.maxHalf := by
    change 4 ≤ TcpEffect.maxHalf.val
    rw [TcpEffect.maxHalf_val]
    scalar_tac
  have owedRead : vecTcpMemory.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref loopbackTcpOwed =
      ok loopbackTcpOwed.slice := rfl
  have owedSize : loopbackTcpOwed.slice.len = 4#usize := rfl
  have cfgRx : loopbackTcpConfig.receive_bytes = 8192#usize := rfl
  have cfgTx : loopbackTcpConfig.send_bytes = 8192#usize := rfl
  have needRows : (TcpEffect.layoutOf loopbackTcpConfig).rows = 2#usize := rfl
  have needOwed : (TcpEffect.layoutOf loopbackTcpConfig).owed = 4#usize := rfl
  refine ⟨row, next, ?_⟩
  rw [TcpEffect.Tcp.new_eq, TcpEffect.max_half_eq, Std.bind_ok]
  simp only [cfgRx, cfgTx, not_lt_of_ge half, decide_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte]
  rw [TcpEffect.layout_eq, Std.bind_ok, row_count_two, Std.bind_ok]
  simp only [needRows, lt_irrefl, ↓reduceIte, owedRead, Std.bind_ok, owedSize, needOwed,
    show (4#usize : Usize) ≠ 0#usize by decide, not_lt_of_ge owedHalf,
    decide_false, Bool.or_self, Bool.false_eq_true,
    tcp_layout_fits_two row rx tx early sacked, tcp_reset_two row next hReset]
  exact ⟨_, rfl, row_count_two next next, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hSt, hPend, hRst, hOrph, hOwes, hChg, hGen, hNow, hRxLen, hRxB, hTxB, hEaR, hSkR, hNextRtt, hResend, hMask⟩

theorem owned_tcp_two_row_constructor (key : Array U8 32#usize) :
    ∃ (row closedRow : LoopbackTcpRow) (tcp : AppVecTcpHost),
      Tcp.new vecTcpMemory loopbackTcpConfig
        { rows := loopbackTwoTcpRows row row, owed := loopbackTcpOwed } key = ok (some tcp) ∧
      tcpRows.count tcp.rows = ok 2#usize ∧
      tcp.rows = loopbackTwoTcpRows closedRow closedRow ∧
      tcp.generation = 0#u64 ∧
      tcp.clock = 0#u64 ∧
      tcp.owed_len = 0#usize ∧
      tcp.prepared = .Nothing ∧
      tcp.turn = 0#usize ∧
      tcp.key = key ∧
      tcp.cookies = none ∧
      tcp.deferred_mask = 0#u8 ∧
      tcp.reports_owed = false ∧
      closedRow.incarnation.state = .Closed ∧
      closedRow.reports.pending = false ∧
      closedRow.reset = .None ∧
      closedRow.orphaned = false ∧
      closedRow.owes = false ∧
      closedRow.changed = false ∧
      closedRow.generation = 0#u64 ∧
      closedRow.now = 0#u64 ∧
      closedRow.recv_buffer.len = 0#usize ∧
      closedRow.recv_buffer.storage = loopbackTcpBuf ∧
      closedRow.send_buffer.storage = loopbackTcpBuf ∧
      closedRow.early.rows = loopbackTcpRuns ∧
      closedRow.sacked.rows = loopbackTcpRuns ∧
      closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT ∧
      closedRow.incarnation.resend = .No := by
  obtain ⟨row, closed, tcp, native, count, rows, generation, clock, owed, prepared, turn, tcpKey,
    cookies, deferred, reports, state, pending, reset, orphaned, owes, changed, rowGeneration,
    rowNow, rxLen, rxStorage, txStorage, early, sacked, rtt, resend, _⟩ := owned_tcp_two_row_constructor_and_mask key
  exact ⟨row, closed, tcp, native, count, rows, generation, clock, owed, prepared, turn, tcpKey,
    cookies, deferred, reports, state, pending, reset, orphaned, owes, changed, rowGeneration,
    rowNow, rxLen, rxStorage, txStorage, early, sacked, rtt, resend⟩

/-- The three-slot fixture changes only the number of connection rows. -/
def loopbackTcpThreeConfig : memory.Config :=
  { loopbackTcpConfig with connections := 3#usize }

/-- The three actual connection-row places in the owned fixture. -/
def loopbackThreeTcpRows (server client spare : LoopbackTcpRow) : alloc.vec.Vec LoopbackTcpRow :=
  vecOf [server, client, spare] (by scalar_tac)

private theorem row_count_three (r0 r1 r2 : LoopbackTcpRow) :
    tcpRows.count (loopbackThreeTcpRows r0 r1 r2) = ok 3#usize :=
  vector_count _

private theorem tcp_reset_three (row next : LoopbackTcpRow)
    (hReset : conn.Conn.reset_closed_in_place bRef bMut eRef eMut row = ok next) :
    memory.reset_rows bRef bMut eRef eMut tcpRows (loopbackThreeTcpRows row row row) =
      ok (loopbackThreeTcpRows next next next) := by
  let zero := loopbackThreeTcpRows row row row
  let one := loopbackThreeTcpRows next row row
  let two := loopbackThreeTcpRows next next row
  have mutRead (current : alloc.vec.Vec LoopbackTcpRow) (i : Usize)
      (read : current.slice.val[i.val]? = some row) :
      tcpRows.row_mut current i =
        ok (some row, fun x => alloc.vec.Vec.mk (current.slice.set_opt i x)) := by
    have same : tcpRows.row_mut current i =
        ok (current.slice.val[i.val]?, fun x => alloc.vec.Vec.mk (current.slice.set_opt i x)) :=
      vector_row_mut current i
    rwa [read] at same
  have resetAt (current result : alloc.vec.Vec LoopbackTcpRow) (i : Usize)
      (write : alloc.vec.Vec.mk (current.slice.set_opt i (some next)) = result) :
      (do let fresh ← conn.Conn.reset_closed_in_place bRef bMut eRef eMut row
          ok (alloc.vec.Vec.mk (current.slice.set_opt i (some fresh)))) = ok result :=
    thenOk hReset (congrArg ok write)
  unfold memory.reset_rows
  rw [row_count_three, Std.bind_ok]
  change memory.reset_rows_loop bRef bMut eRef eMut tcpRows zero 3#usize 0#usize = _
  rw [memory.reset_rows_loop, ite_eq_left (by decide : (0#usize : Usize) < 3#usize)]
  refine thenOk (mutRead zero 0#usize rfl) ?_
  refine thenOk (resetAt zero one 0#usize rfl) ?_
  rw [StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok, memory.reset_rows_loop,
    ite_eq_left (by decide : (1#usize : Usize) < 3#usize)]
  refine thenOk (mutRead one 1#usize rfl) ?_
  refine thenOk (resetAt one two 1#usize rfl) ?_
  rw [StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok, memory.reset_rows_loop,
    ite_eq_left (by decide : (2#usize : Usize) < 3#usize)]
  refine thenOk (mutRead two 2#usize rfl) ?_
  refine thenOk (resetAt two (loopbackThreeTcpRows next next next) 2#usize rfl) ?_
  rw [StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl, Std.bind_ok, memory.reset_rows_loop,
    ite_eq_right (lt_irrefl _)]

private theorem tcp_layout_fits_three (row : LoopbackTcpRow)
    (rx : ring.Ring.capacity bRef bMut row.recv_buffer = ok 8192#usize)
    (tx : ring.Ring.capacity bRef bMut row.send_buffer = ok 8192#usize)
    (early : assemble.Runs.capacity eRef eMut row.early = ok 8#usize)
    (sacked : assemble.Runs.capacity eRef eMut row.sacked = ok 8#usize) :
    memory.buffers_fit bRef bMut eRef eMut tcpRows (loopbackThreeTcpRows row row row)
      (TcpEffect.layoutOf loopbackTcpThreeConfig) = ok true := by
  have fits : memory.row_fits bRef bMut eRef eMut row (TcpEffect.layoutOf loopbackTcpThreeConfig) =
      ok true :=
    TcpTop.row_fits_of_capacities rx tx early sacked (by decide) (by decide)
  let rows := loopbackThreeTcpRows row row row
  have read (i : Usize) (lookup : rows.slice.val[i.val]? = some row) :
      tcpRows.row rows i = ok (some row) := by
    have eq : tcpRows.row rows i = ok rows.slice.val[i.val]? := vector_row rows i
    rwa [lookup] at eq
  unfold memory.buffers_fit
  rw [row_count_three, Std.bind_ok]
  change memory.buffers_fit_loop bRef bMut eRef eMut tcpRows rows
    (TcpEffect.layoutOf loopbackTcpThreeConfig) 3#usize 0#usize = _
  rw [memory.buffers_fit_loop, ite_eq_left (by decide : (0#usize : Usize) < 3#usize)]
  refine thenOk (read 0#usize rfl) ?_
  refine thenOk fits ?_
  simp only [↓reduceIte, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok]
  rw [memory.buffers_fit_loop, ite_eq_left (by decide : (1#usize : Usize) < 3#usize)]
  refine thenOk (read 1#usize rfl) ?_
  refine thenOk fits ?_
  simp only [↓reduceIte, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok]
  rw [memory.buffers_fit_loop, ite_eq_left (by decide : (2#usize : Usize) < 3#usize)]
  refine thenOk (read 2#usize rfl) ?_
  refine thenOk fits ?_
  simp only [↓reduceIte, StackDifftest.usize_add_eq 2#usize 1#usize 3#usize rfl, Std.bind_ok]
  rw [memory.buffers_fit_loop, ite_eq_right (lt_irrefl _)]

/-- Constructive three-row owned `Vec` TCP host constructor with exact initial
host and row readbacks. -/
theorem owned_tcp_three_row_constructor_with_wake_and_mask (key : Array U8 32#usize) :
    ∃ (row closedRow : LoopbackTcpRow) (tcp : AppVecTcpHost),
      Tcp.new vecTcpMemory loopbackTcpThreeConfig
        { rows := loopbackThreeTcpRows row row row, owed := loopbackTcpOwed } key = ok (some tcp) ∧
      tcpRows.count tcp.rows = ok 3#usize ∧
      tcp.rows = loopbackThreeTcpRows closedRow closedRow closedRow ∧
      tcp.generation = 0#u64 ∧
      tcp.clock = 0#u64 ∧
      tcp.owed_len = 0#usize ∧
      tcp.prepared = .Nothing ∧
      tcp.turn = 0#usize ∧
      tcp.key = key ∧
      tcp.cookies = none ∧
      tcp.deferred_mask = 0#u8 ∧
      tcp.reports_owed = false ∧
      closedRow.incarnation.state = .Closed ∧
      closedRow.reports.pending = false ∧
      closedRow.reset = .None ∧
      closedRow.orphaned = false ∧
      closedRow.owes = false ∧
      closedRow.changed = false ∧
      closedRow.generation = 0#u64 ∧
      closedRow.now = 0#u64 ∧
      closedRow.recv_buffer.len = 0#usize ∧
      closedRow.recv_buffer.storage = loopbackTcpBuf ∧
      closedRow.send_buffer.storage = loopbackTcpBuf ∧
      closedRow.early.rows = loopbackTcpRuns ∧
      closedRow.sacked.rows = loopbackTcpRuns ∧
      closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT ∧
      closedRow.incarnation.resend = .No ∧
      closedRow.send_buffer.start = 0#usize ∧
      closedRow.send_buffer.len = 0#usize ∧
      closedRow.incarnation.timers.wake = seq.FAR ∧
      closedRow.incarnation.cold_mask = 0#u8 := by
  obtain ⟨row, _, rx, tx, early, sacked, hRx0, hTx0, hEa0, hSk0⟩ := initial_closed_row
  obtain ⟨next, hReset, hSt, hPend, hRst, hOrph, hOwes, hChg, hGen, hNow, hRxLen, hRxB, hTxB, hEaR, hSkR, hNextRtt, hResend, hSendStart, hSendLen, hWake, hMask⟩ :=
    reset_closed_row_facts row hRx0 hTx0 hEa0 hSk0
  have half : (8192#usize : Usize) ≤ TcpEffect.maxHalf := by
    change 8192 ≤ TcpEffect.maxHalf.val
    rw [TcpEffect.maxHalf_val]
    scalar_tac
  have owedHalf : (4#usize : Usize) ≤ TcpEffect.maxHalf := by
    change 4 ≤ TcpEffect.maxHalf.val
    rw [TcpEffect.maxHalf_val]
    scalar_tac
  have owedRead : vecTcpMemory.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref loopbackTcpOwed =
      ok loopbackTcpOwed.slice := rfl
  have owedSize : loopbackTcpOwed.slice.len = 4#usize := rfl
  have cfgRx : loopbackTcpThreeConfig.receive_bytes = 8192#usize := rfl
  have cfgTx : loopbackTcpThreeConfig.send_bytes = 8192#usize := rfl
  have needRows : (TcpEffect.layoutOf loopbackTcpThreeConfig).rows = 3#usize := rfl
  have needOwed : (TcpEffect.layoutOf loopbackTcpThreeConfig).owed = 4#usize := rfl
  refine ⟨row, next, ?_⟩
  rw [TcpEffect.Tcp.new_eq, TcpEffect.max_half_eq, Std.bind_ok]
  simp only [cfgRx, cfgTx, not_lt_of_ge half, decide_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte]
  rw [TcpEffect.layout_eq, Std.bind_ok, row_count_three, Std.bind_ok]
  simp only [needRows, lt_irrefl, ↓reduceIte, owedRead, Std.bind_ok, owedSize, needOwed,
    show (4#usize : Usize) ≠ 0#usize by decide, not_lt_of_ge owedHalf,
    decide_false, Bool.or_self, Bool.false_eq_true,
    tcp_layout_fits_three row rx tx early sacked, tcp_reset_three row next hReset]
  exact ⟨_, rfl, row_count_three next next next, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hSt, hPend, hRst, hOrph, hOwes, hChg, hGen, hNow, hRxLen, hRxB, hTxB, hEaR, hSkR, hNextRtt, hResend, hSendStart, hSendLen, hWake, hMask⟩

theorem owned_tcp_three_row_constructor_with_wake (key : Array U8 32#usize) :
    ∃ (row closedRow : LoopbackTcpRow) (tcp : AppVecTcpHost),
      Tcp.new vecTcpMemory loopbackTcpThreeConfig
        { rows := loopbackThreeTcpRows row row row, owed := loopbackTcpOwed } key = ok (some tcp) ∧
      tcpRows.count tcp.rows = ok 3#usize ∧
      tcp.rows = loopbackThreeTcpRows closedRow closedRow closedRow ∧
      tcp.generation = 0#u64 ∧
      tcp.clock = 0#u64 ∧
      tcp.owed_len = 0#usize ∧
      tcp.prepared = .Nothing ∧
      tcp.turn = 0#usize ∧
      tcp.key = key ∧
      tcp.cookies = none ∧
      tcp.deferred_mask = 0#u8 ∧
      tcp.reports_owed = false ∧
      closedRow.incarnation.state = .Closed ∧
      closedRow.reports.pending = false ∧
      closedRow.reset = .None ∧
      closedRow.orphaned = false ∧
      closedRow.owes = false ∧
      closedRow.changed = false ∧
      closedRow.generation = 0#u64 ∧
      closedRow.now = 0#u64 ∧
      closedRow.recv_buffer.len = 0#usize ∧
      closedRow.recv_buffer.storage = loopbackTcpBuf ∧
      closedRow.send_buffer.storage = loopbackTcpBuf ∧
      closedRow.early.rows = loopbackTcpRuns ∧
      closedRow.sacked.rows = loopbackTcpRuns ∧
      closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT ∧
      closedRow.incarnation.resend = .No ∧
      closedRow.send_buffer.start = 0#usize ∧
      closedRow.send_buffer.len = 0#usize ∧
      closedRow.incarnation.timers.wake = seq.FAR := by
  obtain ⟨row, closed, tcp, native, count, rows, generation, clock, owed, prepared, turn, tcpKey,
    cookies, deferred, reports, state, pending, reset, orphaned, owes, changed, rowGeneration,
    rowNow, rxLen, rxStorage, txStorage, early, sacked, rtt, resend, txStart, txLen, wake, _⟩ := owned_tcp_three_row_constructor_with_wake_and_mask key
  exact ⟨row, closed, tcp, native, count, rows, generation, clock, owed, prepared, turn, tcpKey,
    cookies, deferred, reports, state, pending, reset, orphaned, owes, changed, rowGeneration,
    rowNow, rxLen, rxStorage, txStorage, early, sacked, rtt, resend, txStart, txLen, wake⟩

/-- Native three-row TCP construction and exact initial row readbacks. -/
theorem owned_tcp_three_row_constructor (key : Array U8 32#usize) :
    ∃ (row closedRow : LoopbackTcpRow) (tcp : AppVecTcpHost),
      Tcp.new vecTcpMemory loopbackTcpThreeConfig
        { rows := loopbackThreeTcpRows row row row, owed := loopbackTcpOwed } key = ok (some tcp) ∧
      tcpRows.count tcp.rows = ok 3#usize ∧
      tcp.rows = loopbackThreeTcpRows closedRow closedRow closedRow ∧
      tcp.generation = 0#u64 ∧
      tcp.clock = 0#u64 ∧
      tcp.owed_len = 0#usize ∧
      tcp.prepared = .Nothing ∧
      tcp.turn = 0#usize ∧
      tcp.key = key ∧
      tcp.cookies = none ∧
      tcp.deferred_mask = 0#u8 ∧
      tcp.reports_owed = false ∧
      closedRow.incarnation.state = .Closed ∧
      closedRow.reports.pending = false ∧
      closedRow.reset = .None ∧
      closedRow.orphaned = false ∧
      closedRow.owes = false ∧
      closedRow.changed = false ∧
      closedRow.generation = 0#u64 ∧
      closedRow.now = 0#u64 ∧
      closedRow.recv_buffer.len = 0#usize ∧
      closedRow.recv_buffer.storage = loopbackTcpBuf ∧
      closedRow.send_buffer.storage = loopbackTcpBuf ∧
      closedRow.early.rows = loopbackTcpRuns ∧
      closedRow.sacked.rows = loopbackTcpRuns ∧
      closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT ∧
      closedRow.incarnation.resend = .No ∧
      closedRow.send_buffer.start = 0#usize ∧
      closedRow.send_buffer.len = 0#usize := by
  obtain ⟨row, closed, tcp, native, count, rows, generation, clock, owed, prepared, turn, tcpKey,
    cookies, deferred, reports, state, pending, reset, orphaned, owes, changed, rowGeneration,
    rowNow, rxLen, rxStorage, txStorage, early, sacked, rtt, resend, txStart, txLen, _⟩ :=
    owned_tcp_three_row_constructor_with_wake key
  exact ⟨row, closed, tcp, native, count, rows, generation, clock, owed, prepared, turn, tcpKey,
    cookies, deferred, reports, state, pending, reset, orphaned, owes, changed, rowGeneration,
    rowNow, rxLen, rxStorage, txStorage, early, sacked, rtt, resend, txStart, txLen⟩

end TwoRowTcp

section TwoRowUdp

open fictionet_layer_udp

private abbrev udpMem := vecUdpMemory .Off
private abbrev udpRows := udpMem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem udp_count_two : udpRows.count loopbackUdpArenas.rows = ok 2#usize :=
  vector_count _

private theorem udp_row_two (idx : Usize) (inside : idx.val < 2) :
    udpRows.row loopbackUdpArenas.rows idx = ok (some loopbackEmptyUdpRow) := by
  refine (vector_row _ _).trans ?_
  obtain zero | one : idx.val = 0 ∨ idx.val = 1 := by omega
  · rw [zero]; rfl
  · rw [one]; rfl

/-- Constructive two-row owned `Vec` UDP constructor with empty queues and
zero initial addresses. -/
theorem owned_udp_two_row_constructor (key : Array U8 32#usize) :
    ∃ udp : AppVecUdpState,
      Udp.new udpMem loopbackUdpConfig (loopbackUdpHostCfg key) loopbackUdpArenas = ok (some udp) ∧
      udpRows.count udp.rows = ok 2#usize ∧
      udp.rows = loopbackUdpArenas.rows ∧
      udp.send_error = none ∧
      udp.deferred_at = core.num.U64.MAX ∧
      udp.source4 = 0#u32 ∧
      udp.source6 = 0#u128 := by
  have metas : loopbackUdpQueue.meta.slice.length = 2 := rfl
  have bytes : loopbackUdpQueue.payload.slice.length = 1452 :=
    (Slice.len_val _).symm.trans ((vecOf_len _ _).trans (List.length_replicate ..))
  have room : 5808 < Usize.max / 2 := by scalar_tac
  have fits : UdpLayerSim.QueuesFit udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst loopbackEmptyUdpRow 2 1452 (Usize.max / 2)
      ⟨loopbackUdpQueue.meta.slice, loopbackUdpQueue.payload.slice, loopbackUdpQueue.meta.slice,
        loopbackUdpQueue.payload.slice⟩ := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  have run := UdpLayerTop.udp_new_unaddressed (mem := udpMem) rfl (vecUdpStorageLaws .Off).rows (vecRows_injective _) rfl
    loopbackUdpConfig key (by decide) (by decide) (show 2 * 2 * 2 < Usize.max by scalar_tac)
    (show 2 * 2 * 1452 < Usize.max by scalar_tac) udp_count_two
    fun i inside => ⟨loopbackUdpQueue.meta, loopbackUdpQueue.meta, loopbackUdpQueue.payload, loopbackUdpQueue.payload, _,
      udp_row_two i inside, fits⟩
  exact ⟨_, run, udp_count_two, rfl, rfl, rfl, rfl, rfl⟩

end TwoRowUdp

#print axioms LoopbackTcpRow
#print axioms loopbackTcpConfig
#print axioms loopbackUdpConfig
#print axioms loopbackTwoTcpRows
#print axioms loopbackTwoTcpRows_len
#print axioms loopbackTcpBuf
#print axioms loopbackTcpRuns
#print axioms loopbackTcpOwed
#print axioms loopbackUdpHostCfg
#print axioms loopbackUdpArenas
#print axioms owned_tcp_two_row_constructor
#print axioms owned_tcp_three_row_constructor
#print axioms owned_tcp_three_row_constructor_with_wake
#print axioms owned_udp_two_row_constructor

end StackGlue.Poll
