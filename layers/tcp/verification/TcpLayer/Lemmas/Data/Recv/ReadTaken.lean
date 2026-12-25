import TcpLayer.Effect.User.ConsumeNonempty
import TcpLayer.Lemmas.Data.Recv.ClosedReceive
import TcpLayer.Lemmas.Data.Recv.ReadableSpec
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Top.Calls.Reads

/-! # A read by place that takes octets

It gives the first unread octets, as many as `out` holds, leaves the rest of `out` as it was, and takes them from
the row with `consume`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerStepClock

set_option autoImplicit false

namespace TcpLayerTopDataRecv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)

theorem read_taken (s : Tcp M Bf Rn Rw Ow) (now : U64) {place : Usize} {out : Slice U8} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows place = ok (some row, back))
    (owned : row.orphaned = false) (some_ : row.recv_buffer.len > 0#usize) (room : out.length ≠ 0)
    (wf : RingWf (bufLaw laws) row.recv_buffer)
    (window : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (scale : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 →
      row.agreed.receive_shift.val ≤ 14 ∧ row.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ count row' written,
      stream.Tcp.read_recv_at mem s now place out =
        ok (.Ok (count, row'.owes), { s with clock := effNow s now, rows := back (some row') }, written) ∧
      user.Conn.consume mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row' ∧
      0 < count.val ∧ count.val = min (Slice.len out).val row.recv_buffer.len.val ∧
      written.length = out.length ∧ written.val.drop count.val = out.val.drop count.val ∧
      written.val.take count.val = (ringBytes (bufLaw laws) row.recv_buffer).take count.val ∧
      row' = { row with
        recv_buffer := row'.recv_buffer
        incarnation.recv_cold := row'.incarnation.recv_cold
        incarnation.cold_mask := row'.incarnation.cold_mask
        owes := row'.owes
        incarnation.ack_owed := row'.incarnation.ack_owed } ∧
      (row'.incarnation.cold_mask &&& conn.COLD_DEFERRED) = (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) ∧
      (row'.owes = false → row.owes = false) := by
  obtain ⟨first, second, front, runs⟩ := ring_front_spec (bufLaw laws) row.recv_buffer wf
  have length := ringBytes_length (bufLaw laws) row.recv_buffer wf
  have positive : 0 < row.recv_buffer.len.val := some_
  obtain ⟨_, _, count, written, ready, counted, octets, run⟩ :=
    TcpTop.read_recv_at_ready (bufLaw laws) select owned wf positive (Nat.pos_of_ne_zero room)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (front.symm.trans ready)
  have given : 0 < count.val := by omega
  have held : count.val ≤ row.recv_buffer.len.val := by omega
  obtain ⟨row', consumed, rest, -, -, -, -, deferred, -, -, owes, -⟩ := TcpLayerTopDataUser.user_consume_spec
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) row count wf
    window (fun sync => (scale sync).1) (fun sync => (scale sync).2)
  have front_ : ((first.val ++ second.val).take count.val).length = count.val := by
    rw [List.length_take, runs, length]; omega
  have outLen : out.val.length = out.length := rfl
  refine ⟨count, row', written, by
      rw [run, (TcpEffect.consume_nonempty_eq (bufLaw laws) given held).trans consumed, Std.bind_ok], consumed, given,
    by rw [Slice.len_val]; exact counted, ?_, ?_, ?_, rest, UScalar.eq_of_val_eq (by simpa using deferred),
    fun no => Bool.eq_false_of_not_eq_true fun yes => by rw [owes yes] at no; cases no⟩
  · change written.val.length = _
    rw [octets, List.length_append, front_, List.length_drop]
    omega
  · rw [octets, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  · rw [octets, List.take_append_of_le_length (by omega), List.take_take, Nat.min_self, runs]

end TcpLayerTopDataRecv
