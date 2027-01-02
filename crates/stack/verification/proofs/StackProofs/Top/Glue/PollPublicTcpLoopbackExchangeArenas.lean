import StackProofs.Lemmas.SameVec
import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage
import TcpLayer.Top.Calls.ClosedWithFlight
import TcpLayer.Top.Calls.DefaultConfig
import TcpLayer.Top.Calls.NewHost
import StackProofs.Top.Glue.PollRowsReadInjectiveVec
import UdpLayer.Top.NewOnClosed

/-! # Owned two-row TCP and UDP arena constructors for bare-IP loopback tests

Constructs a two-connection owned `Vec` `Tcp` host (`8192`-byte RX/TX ring
buffers, `8`-run early/SACK tables, `4` owed-reset slots) and a matching
two-socket owned `Vec` `Udp` state with zero caller setup premises. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open StackEffect.StorageSliceVec
open SameVec (vec_count vec_row)

set_option autoImplicit false

namespace StackGlue.Poll

private def vecOf {α : Type} (xs : List α) (bound : xs.length ≤ Usize.max) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs bound

private theorem vecOf_len {α : Type} (xs : List α) (bound : xs.length ≤ Usize.max) :
    (vecOf xs bound).slice.len.val = xs.length := by
  simp [vecOf, alloc.vec.Vec.from, Slice.len]

/-- Concrete owned TCP row type used by the bare-IP loopback exchange witness. -/
abbrev LoopbackTcpRow :=
  fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)

/-- Two-connection TCP configuration using standard 8192-byte ring buffers,
8-run reassembly and SACK tables, and 4 owed-reset slots. -/
def loopbackTcpConfig : fictionet_layer_tcp.memory.Config :=
  { TcpLayerTopStart.defaultConfig with connections := 2#usize }

/-- Two-socket UDP configuration matching the owned socket set fixture. -/
def loopbackUdpConfig : fictionet_layer_udp.memory.Config :=
  ⟨2#usize⟩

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
  { port := 0#u16, waiting := 0#usize, address := none,
    checked4 := .Unchecked, checked6 := .Unchecked, remote := none,
    bootstrap := .Off, rx := loopbackUdpQueue, tx := loopbackUdpQueue }

/-- Two-row owned UDP arena storage with empty address list. -/
def loopbackUdpArenas : AppVecUdpArenas :=
  { rows := vecOf [loopbackEmptyUdpRow, loopbackEmptyUdpRow] (by scalar_tac),
    addresses := fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE }

/-- Each UDP row has places for datagrams. -/
theorem loopback_udp_places (row) (member : row ∈ loopbackUdpArenas.rows.slice.val) :
    0 < row.rx.meta.slice.val.length := by
  obtain rfl : row = loopbackEmptyUdpRow := by
    simpa using (show row ∈ [loopbackEmptyUdpRow, loopbackEmptyUdpRow] from member)
  decide

section TwoRowTcp

open fictionet_layer_tcp

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private def tcpSentRuns : alloc.vec.Vec assemble.Run :=
  vecOf (List.replicate 120 assemble.Run.EMPTY) (by rw [List.length_replicate]; scalar_tac)

theorem tcpBuf_size : loopbackTcpBuf.slice.len = 8192#usize := by
  apply UScalar.eq_of_val_eq
  unfold loopbackTcpBuf
  rw [vecOf_len, List.length_replicate]
  rfl

theorem loopback_tcp_buf_len : loopbackTcpBuf.slice.length = 8192 := by
  rw [← Slice.len_val, tcpBuf_size]
  rfl

theorem loopback_tcp_runs_len : loopbackTcpRuns.slice.length = 8 :=
  (Slice.len_val _).symm.trans ((vecOf_len _ _).trans List.length_replicate)

/-- Rows on the standard buffers fit a configuration that asks for no more of them. -/
private theorem tcp_arenas_fit {config : memory.Config} {row : LoopbackTcpRow}
    (on : TcpEffect.RowOn loopbackTcpBuf loopbackTcpBuf loopbackTcpRuns loopbackTcpRuns row)
    {rows : alloc.vec.Vec LoopbackTcpRow} (each : ∀ one ∈ rows.slice.val, one = row)
    (places : config.connections = rows.slice.len) (resets : config.resets = 4#usize) :
    TcpTop.Fits vecTcpMemory config { rows, owed := loopbackTcpOwed } := by
  have half : loopbackTcpBuf.slice.length ≤ Usize.max / 2 := by rw [loopback_tcp_buf_len]; scalar_tac
  refine
    { places := fun n counted => ?_, owed := fun o read => ?_, populated := fun n counted i inside => ?_
      rows := fun _ _ i _ one found => ?_ }
  · rw [places, Library.ok_inj ((vec_count rows).symm.trans counted)]
  · obtain rfl : loopbackTcpOwed.slice = o := Library.ok_inj read
    have four : loopbackTcpOwed.slice.length = 4 :=
      (Slice.len_val _).symm.trans ((vecOf_len _ _).trans List.length_replicate)
    rw [four, resets]
    exact ⟨le_rfl, by decide, by scalar_tac⟩
  · rw [← Library.ok_inj ((vec_count rows).symm.trans counted), Slice.len_val] at inside
    exact ⟨_, (vec_row rows i).trans (congrArg ok (List.getElem?_eq_getElem inside))⟩
  · obtain rfl := each one (List.mem_of_getElem? (Library.ok_inj ((vec_row rows i).symm.trans found)))
    refine ⟨fun b read => ?_, fun b read => ?_⟩
    · rw [on.receive] at read
      exact Library.ok_inj read ▸ half
    · rw [on.send] at read
      exact Library.ok_inj read ▸ half

/-- `Tcp::new` on copies of one row gives a host of copies of one closed row. -/
private theorem owned_tcp_constructor (config : memory.Config) (key : Array U8 32#usize) {row : LoopbackTcpRow}
    (on : TcpEffect.RowOn loopbackTcpBuf loopbackTcpBuf loopbackTcpRuns loopbackTcpRuns row)
    {rows : alloc.vec.Vec LoopbackTcpRow} (each : ∀ one ∈ rows.slice.val, one = row) (some_ : 0 < rows.slice.val.length)
    (places : config.connections = rows.slice.len) (resets : config.resets = 4#usize) :
    ∃ closed tcp, Tcp.new vecTcpMemory config { rows, owed := loopbackTcpOwed } key = ok (some tcp) ∧
      TcpTop.NewHost vecTcpMemory { rows, owed := loopbackTcpOwed } key tcp ∧ TcpTop.RowCleared bRef row closed ∧
      tcp.rows.slice.val = List.replicate rows.slice.val.length closed := by
  obtain ⟨tcp, made, new⟩ := TcpTop.new_host vecTcpStorageLaws TcpTop.vecs_count (tcp_arenas_fit on each places resets) key
  have length : tcp.rows.slice.val.length = rows.slice.val.length := by
    simpa [Slice.len] using congrArg UScalar.val
      (Library.ok_inj ((vec_count tcp.rows).symm.trans (new.count.trans (vec_count rows))))
  have read (i : Nat) (below : i < tcp.rows.slice.val.length) : ∃ at_ : Usize,
      tcpRows.row tcp.rows at_ = ok (some tcp.rows.slice.val[i]) ∧ tcpRows.row rows at_ = ok (some row) := by
    obtain ⟨at_, rfl⟩ : ∃ at_ : Usize, at_.val = i :=
      ⟨.ofNatCore i (below.trans_le tcp.rows.slice.property |>.trans_le (by scalar_tac)), UScalar.ofNatCore_val_eq _⟩
    refine ⟨at_, (vec_row _ _).trans (congrArg ok (List.getElem?_eq_getElem below)),
      (vec_row _ _).trans (congrArg ok ?_)⟩
    rw [List.getElem?_eq_getElem (length ▸ below), each _ (List.getElem_mem _)]
  obtain ⟨first, readFirst, givenFirst⟩ := read 0 (length ▸ some_)
  obtain ⟨_, given, cleared⟩ := new.rows first _ readFirst
  cases Library.ok_inj (given.symm.trans givenFirst)
  refine ⟨_, tcp, made, new, cleared, List.eq_replicate_iff.mpr ⟨length, fun one member => ?_⟩⟩
  obtain ⟨i, below, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨at_, readAt, givenAt⟩ := read i below
  exact new.alike at_ first _ _ readAt readFirst (givenAt.trans givenFirst.symm)

/-- A vector is told by its values. -/
private theorem vec_ext {α : Type} {one two : alloc.vec.Vec α} (same : one.slice.val = two.slice.val) : one = two :=
  congrArg alloc.vec.Vec.mk (Slice.ext _ _ same)

private theorem initial_closed_row :
    ∃ row, TcpEffect.RowOn loopbackTcpBuf loopbackTcpBuf loopbackTcpRuns loopbackTcpRuns row :=
  (TcpEffect.closed_with_flight_on (bR := bRef) bMut eRef eMut loopbackTcpRuns loopbackTcpRuns tcpSentRuns rfl rfl).imp fun _ => And.right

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
  obtain ⟨row, on⟩ := initial_closed_row
  obtain ⟨closed, tcp, made, new, cleared, copies⟩ := owned_tcp_constructor loopbackTcpConfig key on
    (rows := loopbackTwoTcpRows row row)
    (fun one (member : one ∈ [row, row]) => by simpa using member)
    (Nat.succ_pos 1) rfl rfl
  have rows : tcp.rows = loopbackTwoTcpRows closed closed := vec_ext copies
  obtain ⟨_, -, receive⟩ := cleared.receive
  obtain ⟨_, -, send⟩ := cleared.send
  exact ⟨row, closed, tcp, made, rows ▸ vec_count _, rows, new.generation, new.clock, new.owed_len, new.prepared, new.turn,
    new.key, new.cookies, new.deferred_mask, new.reports_owed, cleared.state, cleared.reports ▸ by unfold conn.Reports.EMPTY; rfl,
    cleared.reset, cleared.orphaned, cleared.owes, cleared.changed, cleared.generation, cleared.now, by rw [receive],
    by rw [receive, on.receive], by rw [send, on.send], by rw [cleared.early, on.early],
    by rw [cleared.scoreboard, on.sacked], cleared.next_rtt_config, cleared.resend, cleared.cold_mask⟩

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
  obtain ⟨row, on⟩ := initial_closed_row
  obtain ⟨closed, tcp, made, new, cleared, copies⟩ := owned_tcp_constructor loopbackTcpThreeConfig key on
    (rows := loopbackThreeTcpRows row row row)
    (fun one (member : one ∈ [row, row, row]) => by simpa using member)
    (Nat.succ_pos 2) rfl rfl
  have rows : tcp.rows = loopbackThreeTcpRows closed closed closed := vec_ext copies
  obtain ⟨_, -, receive⟩ := cleared.receive
  obtain ⟨_, -, send⟩ := cleared.send
  exact ⟨row, closed, tcp, made, rows ▸ vec_count _, rows, new.generation, new.clock, new.owed_len, new.prepared, new.turn,
    new.key, new.cookies, new.deferred_mask, new.reports_owed, cleared.state, cleared.reports ▸ by unfold conn.Reports.EMPTY; rfl,
    cleared.reset, cleared.orphaned, cleared.owes, cleared.changed, cleared.generation, cleared.now, by rw [receive],
    by rw [receive, on.receive], by rw [send, on.send], by rw [cleared.early, on.early],
    by rw [cleared.scoreboard, on.sacked], cleared.next_rtt_config, cleared.resend, by rw [send], by rw [send], cleared.wake,
    cleared.cold_mask⟩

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
  vec_count _

private theorem udp_row_two (idx : Usize) (inside : idx.val < 2) :
    udpRows.row loopbackUdpArenas.rows idx = ok (some loopbackEmptyUdpRow) := by
  refine (vec_row _ _).trans ?_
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
    loopbackUdpConfig key udp_count_two
    fun i inside => ⟨loopbackUdpQueue.meta, loopbackUdpQueue.meta, loopbackUdpQueue.payload, loopbackUdpQueue.payload, _, _,
      _, .inr ⟨by decide, le_rfl⟩, udp_row_two i inside, fits⟩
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
