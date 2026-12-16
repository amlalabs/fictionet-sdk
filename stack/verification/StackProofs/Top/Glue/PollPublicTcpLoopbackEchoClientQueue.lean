import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAnchor

/-! # Native client send before the first loopback echo frame -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Queue the six echo bytes from the established client. The actual socket
return replaces exactly row one, retaining the server and any listener and
marking input for immediate transmit. -/
theorem bare_ip_loopback_tcp_echo_client_queue
    {serverPort clientPort : U16} {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail) :
    ∃ tx,
      let row := { a.clientRow0 with owes := true, send_buffer := tx }
      let after := { a.ss0.tcp with
        host := { a.ss0.tcp.host with rows := loopbackTcpRowsOf a.serverRow0 row tail.extraRow },
        due_at := 0#u64, input := true, touched := true, room_given := false }
      sockets.tcp_data.TcpSockets.send_slice vecTcpSocketsMemory a.ss0.tcp a.hClient
        loopbackEchoPayload = ok (.Ok 6#usize, after) ∧
      tcpRows.row after.host.rows 1#usize = ok (some row) ∧
      tx.start = 0#usize ∧ tx.len = 6#usize ∧
      ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192 ∧
      RingWf (bufLaw vecTcpStorageLaws) tx ∧
      ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val := by
  let law := bufLaw vecTcpStorageLaws
  let before := a.clientRow0.send_buffer
  have capacity : (law.view before.storage).length = 8192 := by
    have read := law.as_ref before.storage
    change ok before.storage.slice = ok (law.view before.storage) at read
    rw [← Library.ok_inj read]
    exact a.clientEst.sendBufCap
  have empty : before.len = 0#usize := a.clientEst.sendBufLen
  have origin : before.start = 0#usize := a.clientEst.sendBufStart
  have ring : RingWf law before := by
    refine ⟨by rw [capacity]; scalar_tac, by rw [capacity, empty]; decide,
      fun _ => by rw [capacity, origin]; decide, fun h => by rw [capacity] at h; omega⟩
  have fits : loopbackEchoPayload.length ≤ (law.view before.storage).length - before.len.val := by
    rw [loopbackEchoPayload_len, empty, capacity]
    decide
  have below : a.clientRow0.incarnation.send.una.val + (law.view before.storage).length + 4 +
      seq.CYCLE.val < seq.LIMIT.val := by
    rw [a.clientEst.sendUna, capacity]
    exact a.clientEst.seqBound
  have notRefused : user.Conn.send_refusal a.clientRow0 = ok none := by
    unfold user.Conn.send_refusal
    simp [a.clientEst.state, a.clientEst.sendFin]
  obtain ⟨past, limitRead, limitIff⟩ :=
    TcpLayerTopDataUser.user_send_past_limit_spec
      vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
      vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst law a.clientRow0
  have notPast := limitIff.2 below
  subst past
  obtain ⟨take, tx, write, txRing, txCap, count, start, len, bytes, _⟩ :=
    ring_write_spec law before loopbackEchoPayload ring
  have countEq : take = 6#usize := UScalar.eq_of_val_eq (by
    rw [count, min_eq_left fits, loopbackEchoPayload_len]
    rfl)
  subst take
  have txLen : tx.len = 6#usize := UScalar.eq_of_val_eq (by simpa [empty] using len)
  have txBytes : ringBytes law tx = loopbackEchoPayload.val := by
    rw [bytes]
    have beforeBytes : ringBytes law before = [] := by
      unfold ringBytes
      rw [empty]
      exact ringSlice_zero _ _
    rw [beforeBytes, List.nil_append]
    exact List.take_of_length_le (by rw [show loopbackEchoPayload.val.length = 6 from loopbackEchoPayload_len]; decide)
  refine ⟨tx, ?_, loopbackTcpRowsOf_row1 _ _ _, start.trans origin, txLen,
    txCap.trans capacity, txRing, txBytes⟩
  let row := { a.clientRow0 with owes := true, send_buffer := tx }
  obtain ⟨put, nativeRead, putRow⟩ := loopbackTcpRowsOf_row_mut1 a.serverRow0 a.clientRow0 tail.extraRow
  have rowMut : tcpRows.row_mut a.ss0.tcp.host.rows 1#usize = ok (some a.clientRow0, put) := by
    rw [a.hostRows]
    exact nativeRead
  have hostWrite : stream.Tcp.write_send_at vecTcpMemory a.ss0.tcp.host 1#usize loopbackEchoPayload =
      ok (.Ok 6#usize, { a.ss0.tcp.host with rows := loopbackTcpRowsOf a.serverRow0 row tail.extraRow }) := by
    unfold stream.Tcp.write_send_at
    rw [rowMut, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [notRefused, Std.bind_ok]
    dsimp only
    rw [limitRead, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [write, Std.bind_ok, Std.uncurry_apply_pair, ite_eq_left (by decide : (6#usize : Usize) > 0#usize)]
    rw [putRow row]
  unfold sockets.tcp_data.TcpSockets.send_slice
  rw [a.lookupClient, Std.bind_ok]
  dsimp only
  simp only [a.tcpRoomGiven, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  have nativeWrite : stream.Tcp.write_send_at vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst
      a.ss0.tcp.host 1#usize loopbackEchoPayload =
        ok (.Ok 6#usize, { a.ss0.tcp.host with rows := loopbackTcpRowsOf a.serverRow0 row tail.extraRow }) :=
    hostWrite
  rw [nativeWrite, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  rw [ite_eq_left (by decide : (6#usize : Usize) > 0#usize)]
  simp only [sockets.tcp.TcpSockets.mark_input, Std.bind_ok]
  rfl

#print axioms bare_ip_loopback_tcp_echo_client_queue

end StackGlue.Poll
