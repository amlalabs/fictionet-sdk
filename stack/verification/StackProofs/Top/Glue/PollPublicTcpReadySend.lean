import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_slice
import TcpLayer.Effect.Output.TextUntimed
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import StackProofs.Top.Glue.PollTcpHostRan
import StackProofs.Top.Glue.PollTcpReadInPlaceCall

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A fitting nonempty send appends every byte to the reached selected send
ring and records the native input flags and row update. -/
theorem tcpSockets_send_slice_ready
    {ts : TcpSocks} {handle : sockets.TcpHandle} {at_ : Usize}
    {row : conn.Conn B G} {data : Slice U8}
    (storage : TcpStorageLaws TcpMem)
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok at_))
    (rowRead : layer.Rows.row TcpRows ts.host.rows at_ = ok (some row))
    (noRoom : ts.room_given = false)
    (sendState : row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait)
    (noFin : row.incarnation.send.fin = .None) (owned : row.orphaned = false)
    (ring : RingWf (bufLaw storage) row.send_buffer)
    (positive : 0 < data.length)
    (fits : data.length ≤ ((bufLaw storage).view row.send_buffer.storage).length -
      row.send_buffer.len.val)
    (limit : row.incarnation.send.una.val + ((bufLaw storage).view row.send_buffer.storage).length + 4 +
      seq.CYCLE.val < seq.LIMIT.val) :
    ∃ after nextRow,
      sockets.tcp_data.TcpSockets.send_slice tcp ts handle data = ok (.Ok data.len, after) ∧
      layer.Rows.row TcpRows after.host.rows at_ = ok (some nextRow) ∧
      nextRow.owes = true ∧
      ringBytes (bufLaw storage) nextRow.send_buffer =
        ringBytes (bufLaw storage) row.send_buffer ++ data.val ∧
      RingWf (bufLaw storage) nextRow.send_buffer ∧
      (layer.Rows.count TcpRows after.host.rows = layer.Rows.count TcpRows ts.host.rows) ∧
      (∀ i, i ≠ at_ → layer.Rows.row TcpRows after.host.rows i = layer.Rows.row TcpRows ts.host.rows i) ∧
      after.now = ts.now ∧ after.due_at = 0#u64 ∧ after.input = true ∧ after.touched = true ∧
      after.room_given = false := by
  obtain ⟨o, put, get, rowMut⟩ := storage.rows.1 ts.host.rows at_
  have eqRow := Library.ok_inj (get.symm.trans rowRead)
  subst o
  have notRefused : user.Conn.send_refusal row = ok none := by
    unfold user.Conn.send_refusal
    rcases sendState with h | h <;> simp [h, noFin]
  obtain ⟨past, limitRead, hLimit⟩ := TcpLayerTopDataUser.user_send_past_limit_spec
    tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
    tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw storage) row
  have notPast := hLimit.2 limit
  subst past
  obtain ⟨wrote, ring', write, ringWf, _, count, _, _, hBytes, _⟩ :=
    ring_write_spec (bufLaw storage) row.send_buffer data ring
  have countEq : wrote = data.len := UScalar.eq_of_val_eq (count.trans (min_eq_left fits))
  subst wrote
  have pos : data.len > 0#usize := by
    change 0 < data.length
    exact positive
  let nextRow : conn.Conn B G := { row with owes := true, send_buffer := ring' }
  let hostAfter : Tcp TM B G C O := writtenHost ts.host ts.now (put (some nextRow)) nextRow
  let after : TcpSocks :=
    { ts with host := hostAfter, due_at := 0#u64, input := true, touched := true, room_given := false }
  have hostWrite : stream.Tcp.write_send_at TcpMem ts.host ts.now at_ data = ok (.Ok data.len, hostAfter) := by
    unfold stream.Tcp.write_send_at
    rw [rowMut, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [ite_eq_right (Bool.eq_false_iff.mp owned), notRefused, Std.bind_ok]
    dsimp only
    rw [limitRead, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [write, Std.bind_ok, Std.uncurry_apply_pair, ite_eq_left pos, TcpEffect.text_untimed_eq,
      Std.bind_ok, TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair, TcpLayerStepClock.stepped_eq]
    rfl
  have socketSend : sockets.tcp_data.TcpSockets.send_slice tcp ts handle data =
      ok (.Ok data.len, after) := by
    unfold sockets.tcp_data.TcpSockets.send_slice
    rw [lookup, Std.bind_ok]
    dsimp only
    simp only [noRoom, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    rw [hostWrite, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [ite_eq_left pos]
    simp only [sockets.tcp.TcpSockets.mark_input, Std.bind_ok]
    rfl
  obtain ⟨sameCount, rowsAfter⟩ := storage.rows.2.1 ts.host.rows at_ row put rowMut nextRow
  have exactBytes : ringBytes (bufLaw storage) ring' =
      ringBytes (bufLaw storage) row.send_buffer ++ data.val := by
    simpa using hBytes
  refine ⟨after, nextRow, socketSend, ?_, rfl, exactBytes, ringWf, sameCount, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact (rowsAfter at_).trans (by rw [ite_eq_left rfl])
  · intro i hi
    exact (rowsAfter i).trans (by rw [ite_eq_right hi])

#print axioms tcpSockets_send_slice_ready

end StackGlue.Poll
