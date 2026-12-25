import StackProofs.Effect.Sockets.TcpConsume
import StackProofs.Effect.Sockets.TcpReadInto
import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Top.Glue.PollPublicTcpPeekConsume
import StackProofs.Top.Glue.PollReturnsTcpReads
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import TcpLayer.Lemmas.Data.Recv.CallReceiveRecords
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Top.Calls.Readable
import TcpLayer.Top.Join.RowsKept

/-! # `consume` and `recv_slice` of a TCP socket return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv (RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

/-- `consume_nonempty` runs where `consume` runs, for a count from one to the unread octets. -/
theorem user_conn_nonempty_of_consume {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row row1 : conn.Conn B E} {count : Usize}
    (some_ : 0 < count.val) (held : count.val ≤ row.recv_buffer.len.val)
    (ran : user.Conn.consume bR bM eR eM row count = ok row1) :
    ∃ row2, user.Conn.consume_nonempty bR bM eR eM row count = ok row2 := by
  unfold user.Conn.consume at ran
  unfold user.Conn.consume_nonempty
  have takes : (if count < row.recv_buffer.len then ok count else ok row.recv_buffer.len) = ok count := by
    by_cases less : count < row.recv_buffer.len
    · rw [ite_eq_left less]
    · rw [ite_eq_right less, show row.recv_buffer.len = count from UScalar.eq_of_val_eq (by
        have : ¬ count.val < row.recv_buffer.len.val := less
        omega)]
  rw [takes, Std.bind_ok] at ran
  obtain ⟨ring, rings, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨cold, colds, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨self1, selfs, ran⟩ := Library.bind_ok_inv ran
  rw [rings, Std.bind_ok, colds, Std.bind_ok, selfs, Std.bind_ok]
  have whole : ∀ state, self1.incarnation.state = state →
      ({ self1 with incarnation := { self1.incarnation with state } } : conn.Conn B E) = self1 := by
    intro _ same; rw [← same]
  obtain ⟨window, windows, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨capacity, capacities, ran⟩ := Library.bind_ok_inv ran
  simp only [lift, Std.bind_ok] at ran
  have positive : count > 0#usize := some_
  cases state : self1.incarnation.state <;> rw [state] at ran <;>
    simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, positive, whole _ state] at ran ⊢
  case Established | FinWait1 | FinWait2 =>
    obtain ⟨twice, doubles, ran⟩ := Library.bind_ok_inv ran
    rw [windows, Std.bind_ok, capacities, Std.bind_ok]
    simp only [lift, Std.bind_ok, doubles]
    split at ran
    · rename_i less
      rw [ite_eq_left less]
      unfold user.Conn.consume_window_update
      obtain ⟨next, nexts, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨shifted, shifts, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨least, leasts, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨scaled, scales, _⟩ := Library.bind_ok_inv ran
      rw [nexts, Std.bind_ok, shifts, Std.bind_ok, leasts, Std.bind_ok, scales, Std.bind_ok]
      split <;> exact ⟨_, rfl⟩
    · rename_i more
      rw [ite_eq_right more]
      exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {one : p.TcpTable}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- Every row of a live TCP table satisfies the receive ring, window and scale clauses. -/
theorem TcpTableLive.receive_premises (live : TcpTableLive p m one) {at_ : Usize} {row : conn.Conn p.B p.G}
    (read : layer.Rows.row (TcpMem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst one.host.rows at_ = ok (some row)) :
    RingWf (bufLaw p.storage.tcpLayer) row.recv_buffer ∧
    row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824 ∧
    (row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨
        row.incarnation.state = .FinWait2 →
      row.incarnation.agreed.receive_shift.val ≤ 14 ∧ row.incarnation.recv.next.val ≤ seq.LIMIT.val - 2) := by
  obtain ⟨n, counted⟩ := live.count
  obtain ⟨_, _, _, _, top, _⟩ := live
  obtain ⟨_, _, rows, _, _⟩ := top.witness
  exact TcpLayerTopDataRecv.receive_row rows.1
    (TcpLayerTopJoin.slotSome_of_read p.storage.tcpLayer ⟨n, counted⟩ read)

private theorem TcpTableLive.consumes (live : TcpTableLive p m one) {at_ : Usize} {row : conn.Conn p.B p.G}
    (read : layer.Rows.row (TcpMem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst one.host.rows at_ = ok (some row))
    {count : Usize} (some_ : 0 < count.val) (held : count.val ≤ row.recv_buffer.len.val) :
    ∃ row1, user.Conn.consume_nonempty (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst
      (TcpMem).coreconvertAsMutSelf_BufferSliceU8Inst (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
      (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst row count = ok row1 := by
  obtain ⟨ring, window, open_⟩ := live.receive_premises read
  obtain ⟨_, ran, _⟩ := TcpLayerTopDataUser.user_consume_spec (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
    (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst (bufLaw p.storage.tcpLayer) row count ring window
    (fun state => (open_ state).1) (fun state => (open_ state).2)
  exact user_conn_nonempty_of_consume some_ held ran

theorem TcpTableLive.read_recv_at (live : TcpTableLive p m one) (now : U64) (at_ : Usize) (out : Slice U8) :
    ∃ answer next filled, stream.Tcp.read_recv_at TcpMem one.host now at_ out = ok (answer, next, filled) := by
  suffices returns : ∃ r, stream.Tcp.read_recv_at TcpMem one.host now at_ out = ok r by
    obtain ⟨⟨answer, next, filled⟩, run⟩ := returns
    exact ⟨answer, next, filled, run⟩
  obtain ⟨found, back, read, place⟩ := p.storage.tcpLayer.rows.1 one.host.rows at_
  by_cases gone : ∀ row, found = some row → row.orphaned = true
  · exact ⟨_, TcpTop.read_recv_at_absent place gone out⟩
  obtain ⟨row, rfl, held⟩ : ∃ row, found = some row ∧ row.orphaned = false := by
    simpa only [not_forall, exists_prop, Bool.not_eq_true] using gone
  rcases Nat.eq_zero_or_pos row.recv_buffer.len.val with zero | unread
  · exact ⟨_, TcpTop.read_recv_at_nothing place held (UScalar.eq_of_val_eq zero) out⟩
  rcases Nat.eq_zero_or_pos out.length with none_ | room
  · exact ⟨_, TcpTop.read_recv_at_no_room place held unread none_⟩
  obtain ⟨_, _, count, _, _, counted, _, reads⟩ :=
    TcpTop.read_recv_at_ready (bufLaw p.storage.tcpLayer) place held (live.rings read).2 unread room
  obtain ⟨row1, consumed⟩ := live.consumes read (count := count) (by omega) (by omega)
  exact ⟨_, by rw [reads, consumed, Std.bind_ok]⟩

theorem TcpTableLive.read_into (live : TcpTableLive p m one) (at_ : Usize) (out : Slice U8) :
    ∃ r, sockets.tcp_data.TcpSockets.read_into p.tcp one at_ out = ok r := by
  obtain ⟨answer, next, filled, reads⟩ := live.read_recv_at one.now at_ out
  exact StackEffect.tcpSockets_read_into_returns p.storage.tcpEntries tcp_recv_error_returns ⟨_, reads⟩

theorem PublicReached.tcpRecvSlice_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (out : Slice U8) :
    (PublicAsk.tcpRecvSlice handle minted out : PublicAsk p).Returns before := by
  suffices returns : ∃ r, sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok r by
    obtain ⟨⟨answer, next, filled⟩, run⟩ := returns
    exact ⟨answer, next, filled, run⟩
  unfold sockets.tcp_data.TcpSockets.recv_slice
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => exact ⟨_, rfl⟩
  | Ok slot =>
    obtain ⟨_, ready⟩ := tcp_row_ready_returns before.sockets.tcp slot
    obtain ⟨_, may⟩ := tcp_row_may_recv_returns before.sockets.tcp slot
    simp only [ready, may, Std.bind_ok]
    split
    · exact reached.tcpLive.read_into slot out
    · split
      · exact ⟨_, rfl⟩
      · obtain ⟨listens, asked⟩ := tcp_listens_returns before.sockets.tcp slot
        rw [tcp_recv_none_eq out asked]
        split
        · exact ⟨_, rfl⟩
        · exact reached.tcpLive.read_into slot out

theorem TcpTableLive.consume_returns (live : TcpTableLive p m one) (handle : sockets.TcpHandle) (count : Usize) :
    ∃ answer next, sockets.tcp_data.TcpSockets.consume p.tcp one handle count = ok (answer, next) := by
  suffices returns : ∃ answer next, StackEffect.TcpConsumeRun p.tcp one handle count answer next by
    obtain ⟨answer, next, run⟩ := returns
    exact ⟨answer, next, StackEffect.tcpSockets_consume_effect.mpr run⟩
  obtain ⟨found, read⟩ := tcp_row_of_returns one handle
  cases found with
  | Err _ => exact ⟨_, _, .badHandle read⟩
  | Ok slot =>
    obtain ⟨said, named⟩ := tcp_recv_name_returns one slot
    cases said with
    | Err _ => exact ⟨_, _, .noConnection read named⟩
    | Ok nm =>
      by_cases none_ : count = 0#usize
      · exact ⟨_, _, .zero read named none_⟩
      obtain ⟨first, second, runs, small⟩ := live.readable_small nm
      obtain ⟨shown, showed⟩ := StackEffect.tcpSockets_shown_at_returns p.storage.tcpEntries slot one
      by_cases fits : StackEffect.TcpGiven first second shown count
      · obtain ⟨_, written⟩ := StackEffect.tcpSockets_set_shown_returns p.storage.tcpEntries slot
          (core.num.Usize.saturating_sub shown count) one
        obtain ⟨_, _, ran⟩ := live.host_call one.now (.ReceiveRead nm count) nofun nofun
        exact ⟨_, _, .taken read named none_ runs small showed fits written ran⟩
      · exact ⟨_, _, .tooMany read named runs small showed fits⟩

theorem PublicReached.tcpConsume_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (count : Usize) :
    (PublicAsk.tcpConsume handle minted count : PublicAsk p).Returns before :=
  reached.tcpLive.consume_returns handle count

/-- Every state reached from `PublicNetStart` by a `PublicTrace` satisfies the five
premises `tcpSockets_consume_after_peek_slice_received` asks of a `peek_slice` that
copied at least one octet: the row read, `ownsName`, `RingWf`, the receive window
limit, and the scale clause. -/
theorem public_trace_tcp_peek_slice_receive_premises
    {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final)
    {handle : sockets.TcpHandle} {out written : Slice U8} {count : Usize}
    {after : p.TcpTable}
    (peeked : sockets.tcp_data.TcpSockets.peek_slice p.tcp final.sockets.tcp handle out =
      ok (.Ok count, after, written))
    (nonzero : count ≠ 0#usize) :
    ∃ slot nm conn,
      sockets.tcp.TcpSockets.row_of p.tcp final.sockets.tcp handle = ok (.Ok slot) ∧
      sockets.tcp_data.TcpSockets.recv_name p.tcp final.sockets.tcp slot = ok (.Ok nm) ∧
      layer.Rows.row (TcpMem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        final.sockets.tcp.host.rows nm.row = ok (some conn) ∧
      (conn.generation = nm.generation ∧ conn.orphaned = false) ∧
      RingWf (bufLaw p.storage.tcpLayer) conn.recv_buffer ∧
      conn.incarnation.recv.edge.val - conn.incarnation.recv.next.val ≤ 1073741824 ∧
      (conn.incarnation.state = .Established ∨ conn.incarnation.state = .FinWait1 ∨
          conn.incarnation.state = .FinWait2 →
        conn.incarnation.agreed.receive_shift.val ≤ 14 ∧
          conn.incarnation.recv.next.val ≤ seq.LIMIT.val - 2) := by
  obtain ⟨_, finalModel, _, _, _, _, _, _, done, _⟩ := public_net_trace_correspondence p start calls
  have peek := StackEffect.tcpSockets_peek_slice_effect.mp peeked
  generalize asked :
    (core.result.Result.Ok count : core.result.Result Usize sockets.tcp.RecvError) = shownAnswer at peek
  cases peek with
  | badHandle | noConnection => cases asked
  | @noneReady _ _ _ _ said _ _ =>
    cases said with
    | Err _ => cases asked
    | Ok _ => cases asked; exact absurd rfl nonzero
  | @copied slot _ _ nm first second _ _ row named runs some_ _ _ _ =>
    have nonempty : 0 < first.length + second.length := by omega
    obtain ⟨conn, rowRead, gen, owned⟩ := TcpTop.readable_nonempty_live runs nonempty
    obtain ⟨ring, window, scale⟩ := done.tcpLive.receive_premises rowRead
    exact ⟨slot, nm, conn, row, named, rowRead, ⟨gen, owned⟩, ring, window, scale⟩

/-- On any state reached by public calls from `PublicNetStart`, `consume` of the count
`peek_slice` just returned is never refused and, whenever `count ≠ 0`, the TCP layer
answers `TcpHostAnswer.Received count` across both runs of the receive ring. -/
theorem public_trace_tcp_consume_after_peek_slice
    {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final)
    {handle : sockets.TcpHandle} {out written : Slice U8} {count : Usize}
    {after next : p.TcpTable} {answer : core.result.Result Unit sockets.tcp.RecvError}
    (peeked : sockets.tcp_data.TcpSockets.peek_slice p.tcp final.sockets.tcp handle out =
      ok (.Ok count, after, written))
    (ran : sockets.tcp_data.TcpSockets.consume p.tcp after handle count = ok (answer, next)) :
    answer = .Ok () ∧ (count ≠ 0#usize → ∃ slot nm conn first second shownAfter mid,
      sockets.tcp.TcpSockets.row_of p.tcp final.sockets.tcp handle = ok (.Ok slot) ∧
      sockets.tcp_data.TcpSockets.recv_name p.tcp final.sockets.tcp slot = ok (.Ok nm) ∧
      layer.Rows.row (TcpMem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        final.sockets.tcp.host.rows nm.row = ok (some conn) ∧
      stream.Tcp.readable TcpMem final.sockets.tcp.host nm = ok (first, second) ∧
      first.length + second.length = conn.recv_buffer.len.val ∧
      count.val = min out.length (first.length + second.length) ∧
      written.val = (first.val ++ second.val).take count.val ++ out.val.drop count.val ∧
      Tcp.host_call TcpMem final.sockets.tcp.host final.sockets.tcp.now (.ReceiveRead nm count) =
        ok (.Received count, next.host) ∧
      sockets.tcp_data.TcpSockets.shown_at p.tcp after slot = ok shownAfter ∧
      StackEffect.TcpShownWritten p.tcp slot
        (core.num.Usize.saturating_sub shownAfter count) after mid ∧
      next = { mid with host := next.host, due_at := 0#u64, input := true, touched := true }) := by
  by_cases zero : count = 0#usize
  · subst zero
    exact ⟨(tcpSockets_consume_after_peek_slice p.storage.tcpEntries peeked ran).1,
      fun h => absurd rfl h⟩
  · obtain ⟨slot, nm, conn, lookup, named, rowRead, owner, ring, window, scale⟩ :=
      public_trace_tcp_peek_slice_receive_premises start calls peeked zero
    obtain ⟨okAns, rest⟩ := tcpSockets_consume_after_peek_slice_received p.storage.tcpEntries p.storage.tcpLayer
      lookup named rowRead owner ring window scale peeked ran
    refine ⟨okAns, fun _ => ?_⟩
    obtain ⟨first, second, shownAfter, mid, hRuns, hRingLen, hCounted, hBytes, hCalled, hShowed, hWrote, hNext⟩ :=
      rest zero
    exact ⟨slot, nm, conn, first, second, shownAfter, mid,
      lookup, named, rowRead, hRuns, hRingLen, hCounted, hBytes, hCalled, hShowed, hWrote, hNext⟩

/-- On any state reached by public calls from `PublicNetStart`, after `peek_slice` returns
`Ok count`, `consume` of `count` returns `Ok ()` and, whenever `count ≠ 0`, the TCP layer
answers `TcpHostAnswer.Received count` across both runs of the receive ring. -/
theorem public_trace_tcp_peek_slice_then_consume
    {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final)
    {handle : sockets.TcpHandle} {out written : Slice U8} {count : Usize}
    {after : p.TcpTable}
    (peeked : sockets.tcp_data.TcpSockets.peek_slice p.tcp final.sockets.tcp handle out =
      ok (.Ok count, after, written)) :
    ∃ next,
      sockets.tcp_data.TcpSockets.consume p.tcp after handle count = ok (.Ok (), next) ∧
      (count ≠ 0#usize → ∃ slot nm conn first second shownAfter mid,
        sockets.tcp.TcpSockets.row_of p.tcp final.sockets.tcp handle = ok (.Ok slot) ∧
        sockets.tcp_data.TcpSockets.recv_name p.tcp final.sockets.tcp slot = ok (.Ok nm) ∧
        layer.Rows.row (TcpMem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          final.sockets.tcp.host.rows nm.row = ok (some conn) ∧
        stream.Tcp.readable TcpMem final.sockets.tcp.host nm = ok (first, second) ∧
        first.length + second.length = conn.recv_buffer.len.val ∧
        count.val = min out.length (first.length + second.length) ∧
        written.val = (first.val ++ second.val).take count.val ++ out.val.drop count.val ∧
        Tcp.host_call TcpMem final.sockets.tcp.host final.sockets.tcp.now (.ReceiveRead nm count) =
          ok (.Received count, next.host) ∧
        sockets.tcp_data.TcpSockets.shown_at p.tcp after slot = ok shownAfter ∧
        StackEffect.TcpShownWritten p.tcp slot
          (core.num.Usize.saturating_sub shownAfter count) after mid ∧
        next = { mid with host := next.host, due_at := 0#u64, input := true, touched := true }) := by
  obtain ⟨_, finalModel, _, _, _, _, _, _, done, _⟩ := public_net_trace_correspondence p start calls
  have hostEq : after.host = final.sockets.tcp.host := (StackEffect.tcpSockets_peek_slice_effect.mp peeked).host
  obtain ⟨answer, next, ran⟩ := (done.tcpLive.of_host hostEq).consume_returns handle count
  obtain ⟨rfl, rest⟩ := public_trace_tcp_consume_after_peek_slice start calls peeked ran
  exact ⟨next, ran, rest⟩

#print axioms PublicReached.tcpRecvSlice_returns
#print axioms PublicReached.tcpConsume_returns
#print axioms public_trace_tcp_peek_slice_receive_premises
#print axioms public_trace_tcp_consume_after_peek_slice
#print axioms public_trace_tcp_peek_slice_then_consume

end StackGlue.Poll
