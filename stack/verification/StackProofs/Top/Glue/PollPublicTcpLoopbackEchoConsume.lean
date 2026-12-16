import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSecondPoll
import StackProofs.Top.Glue.PollPublicTcpPeekConsume
import TcpLayer.Effect.User.Consume
import TcpLayer.Effect.User.Receive
import TcpLayer.Effect.Tcp.HostReceive
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Stream.Named
import TcpLayer.Effect.Stream.Readable

/-! # Exact native consume of the complete six-octet echo run -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Consuming the entire contiguous run clears its indices and preserves storage. -/
def loopbackEchoClearedReceive (row : LoopbackTcpRow) : LoopbackTcpRow :=
  { row with recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize } }

/-- The actual receive command names the same live row whose contiguous run is available. -/
theorem loopback_echo_readable_at (host : AppVecTcpHost) (row : LoopbackTcpRow)
    (slotName : fictionet_interface_streams.tcp.TcpName) (first second : Slice U8)
    (lookup : tcpRows.row host.rows slotName.row = ok (some row))
    (owned : ownsName row slotName.generation) (state : row.incarnation.state = .Established)
    (ready : stream.ready_of bRef bMut eRef eMut row = ok (first, second)) :
    stream.Tcp.readable vecTcpMemory host slotName = ok (first, second) := by
  have live : row.incarnation.state ≠ .Closed := by
    rw [state]
    intro impossible
    cases impossible
  have named := (named_effect vecTcpMemory host slotName (some row)).2 (.live lookup ⟨live, owned⟩)
  exact (readable_effect vecTcpMemory host slotName (first, second)).2 (.live named ready)

/-- With 8186 bytes still advertised, consuming six bytes does not trigger a
second window-update ACK. The native call clears only the receive ring indices. -/
theorem loopback_echo_consume_six_row (row : LoopbackTcpRow)
    (state : row.incarnation.state = .Established) (len : row.recv_buffer.len = 6#usize)
    (early : row.early.len = 0#usize) (cold : row.incarnation.cold_mask &&& conn.COLD_RX = 0#u8)
    (retained : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8186)
    (capacity : row.recv_buffer.storage.val.length = 8192) :
    user.Conn.consume bRef bMut eRef eMut row 6#usize = ok (loopbackEchoClearedReceive row) := by
  let cleared := loopbackEchoClearedReceive row
  have trim : consumeTrim bRef bMut row 6#usize = ok cleared.recv_buffer := by
    unfold consumeTrim
    rw [len, early]
    simp only [le_refl, decide_true, Bool.and_self, ↓reduceIte]
    rfl
  have remember : consumeRemember bRef bMut eRef eMut row cleared.recv_buffer = ok cleared := by
    unfold consumeRemember
    simp only [cold, lift, Std.bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have offered : conn.Conn.receive_window bRef bMut eRef eMut cleared = ok 8186#u64 := by
    rw [conn.Conn.receive_window_eq, TcpEffect.sub0_eq]
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    rw [Library.u64_saturating_sub_val]
    change row.incarnation.recv.edge.val - row.incarnation.recv.next.val = 8186
    rw [retained]
    omega
  have cap : ring.Ring.capacity bRef bMut cleared.recv_buffer = ok 8192#usize := by
    rw [TcpEffect.capacity_eq (s := row.recv_buffer.storage.slice) rfl]
    congr 1
    exact UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact capacity)
  have doubled : (2#u64 : U64) * 8186#u64 = ok 16372#u64 := by
    obtain ⟨product, run, value⟩ := Library.ok_of_spec
      (UScalar.mul_spec (x := 2#u64) (y := 8186#u64) (by scalar_tac))
    rwa [show product = 16372#u64 from UScalar.eq_of_val_eq value] at run
  have update : consumeWindowUpdate bRef bMut eRef eMut cleared
      (if 6#usize < row.recv_buffer.len then 6#usize else row.recv_buffer.len) 8186#u64
      (UScalar.cast .U64 8192#usize) = ok cleared := by
    have established : cleared.incarnation.state = .Established := state
    have eta : ({ cleared with incarnation.state := .Established } : LoopbackTcpRow) = cleared := by rw [← established]
    simp [consumeWindowUpdate, established, len, doubled, eta, Std.bind_ok,
      show (6#usize : Usize) > 0#usize by decide]
  exact (conn_consume_effect bRef bMut eRef eMut row 6#usize cleared).2 (.consumed trim remember offered cap update)

/-- The actual host receive command consumes six bytes on the same named slot,
with exact native one-slot writeback. -/
theorem loopback_echo_host_consume_six (host : AppVecTcpHost) (row : LoopbackTcpRow)
    (slotName : fictionet_interface_streams.tcp.TcpName) (clock : host.clock = 0#u64) (now : row.now = 0#u64)
    (lookup : host.rows.slice.val[slotName.row.val]? = some row)
    (owned : ownsName row slotName.generation) (state : row.incarnation.state = .Established)
    (len : row.recv_buffer.len = 6#usize)
    (consume : user.Conn.consume bRef bMut eRef eMut row 6#usize = ok (loopbackEchoClearedReceive row)) :
    let rows := alloc.vec.Vec.mk (host.rows.slice.set_opt slotName.row (some (loopbackEchoClearedReceive row)))
    Tcp.host_call vecTcpMemory host 0#u64 (.ReceiveRead slotName 6#usize) = ok (.Received 6#usize, { host with rows := rows }) := by
  rw [Tcp.host_call_eq, loopback_step_clock_zero host clock, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  rw [Tcp.host_receive_eq]
  have read : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows slotName.row =
      ok (some row, fun next => alloc.vec.Vec.mk (host.rows.slice.set_opt slotName.row next)) :=
    (loopback_vec_row_mut host.rows slotName.row).trans (congrArg
      (fun found => ok (found, fun next => alloc.vec.Vec.mk (host.rows.slice.set_opt slotName.row next))) lookup)
  rw [read, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  have matchRun : conn.Conn.matches_name bRef bMut eRef eMut row slotName.generation = ok true := by
    rw [conn.Conn.matches_name_eq, (matchesName_iff row slotName.generation).2 owned]
  rw [matchRun, Std.bind_ok, ite_eq_left rfl, ite_eq_right (by rw [now]; decide), Std.bind_ok]
  have eta : ({ row with now := row.now } : LoopbackTcpRow) = row := rfl
  rw [eta]
  have receive : user.Conn.receive bRef bMut eRef eMut row = ok .Ready := by
    rw [receive_eq]
    unfold receiveAnswer
    rw [state, len]
    rfl
  rw [receive, Std.bind_ok]
  dsimp only
  rw [len, ite_eq_right (by decide : ¬ (6#usize : Usize) < 6#usize), Std.bind_ok, consume, Std.bind_ok]

#print axioms loopback_echo_readable_at
#print axioms loopback_echo_consume_six_row
#print axioms loopback_echo_host_consume_six

end StackGlue.Poll
