import CoreProofs.Lemmas.Loop.For
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Lemmas.SameVec
import StackProofs.Lemmas.StackStorageSliceVec

/-! # The socket set on the heap: made exactly when both row counts fit `u32` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec SameVec
open Loop (loopIndex_next)

set_option autoImplicit false

namespace StackEffect

private theorem tcp_entries (n : Usize) :
    ∀ (left : Nat) (i : Usize), n.val - i.val = left →
      sockets.tcp.TcpSockets.entries_match_loop n (same sockets.TcpEntry.EMPTY n).slice i =
        ok (same sockets.TcpEntry.EMPTY n).slice := by
  intro left
  induction left with
  | zero =>
    intro i gap
    rw [sockets.tcp.TcpSockets.entries_match_loop, ite_eq_right (show ¬ i < n by show ¬ i.val < n.val; omega)]
  | succ left more =>
    intro i gap
    have below : i.val < n.val := by omega
    obtain ⟨next, inc, nextVal⟩ := loopIndex_next i n below
    rw [sockets.tcp.TcpSockets.entries_match_loop, ite_eq_left (show i < n from below), update_same _ below,
      Std.bind_ok, inc, Std.bind_ok]
    exact more next (by omega)

private theorem udp_entries (n : Usize) :
    ∀ (left : Nat) (i : Usize), n.val - i.val = left →
      sockets.udp.UdpSockets.entries_match_loop n (same sockets.UdpEntry.EMPTY n).slice i =
        ok (same sockets.UdpEntry.EMPTY n).slice := by
  intro left
  induction left with
  | zero =>
    intro i gap
    rw [sockets.udp.UdpSockets.entries_match_loop, ite_eq_right (show ¬ i < n by show ¬ i.val < n.val; omega)]
  | succ left more =>
    intro i gap
    have below : i.val < n.val := by omega
    obtain ⟨next, inc, nextVal⟩ := loopIndex_next i n below
    rw [sockets.udp.UdpSockets.entries_match_loop, ite_eq_left (show i < n from below), update_same _ below,
      Std.bind_ok, inc, Std.bind_ok]
    exact more next (by omega)

/-- `row_u32` numbers a row count when it fits `u32`. -/
theorem row_u32_answers (n : Usize) : ∃ o, sockets.row_u32 n = ok o ∧ (o.isSome ↔ n.val ≤ U32.max) := by
  have most : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
    rw [U32.cast_Usize_val_eq]
    simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  unfold sockets.row_u32
  simp only [lift, Std.bind_ok]
  by_cases over : n > (UScalar.cast .Usize core.num.U32.MAX : Usize)
  · have over' : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < n.val := over
    exact ⟨none, by rw [ite_eq_left over], by simp; omega⟩
  · have over' : ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < n.val := over
    exact ⟨_, by rw [ite_eq_right over], by simp; omega⟩

/-- `SocketSet::new` on `connections` and `count` new entries, over layers of as many rows that are not in use,
with the capacities the layers tell, always answers: a set exactly when both counts fit `u32`, and otherwise
`TooManyRows`. The memory of UDP may be any, whose entries are written as that many new ones. -/
theorem socket_set_new_answers {UM UE U P Rows Addr : Type} {udpMem : sockets.UdpMemory UM UE U P Rows Addr} (id : U32)
    {connections count : Usize}
    {tcp : fictionet_layer_tcp.Tcp Unit (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
        (alloc.vec.Vec fictionet_layer_tcp.assemble.Run))) (alloc.vec.Vec fictionet_layer_tcp.Owed)}
    {udp : fictionet_layer_udp.Udp UM U P Rows Addr} {entries : UE} {back : Slice sockets.UdpEntry → UE}
    (tcpRows : tcp.rows.slice.len = connections)
    (udpRows : udpMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count udp.rows = ok count)
    (written : udpMem.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut entries =
      ok ((same sockets.UdpEntry.EMPTY count).slice, back)) (kept : back (same sockets.UdpEntry.EMPTY count).slice = entries)
    (tcpFree : fictionet_layer_tcp.stream.Tcp.in_use vecTcpMemory tcp = ok false)
    (udpFree : fictionet_layer_udp.Udp.in_use udpMem.fictionet_layer_udpmemoryMemoryInst udp = ok false)
    (capacities : sockets.Capacities)
    (told : ∃ buffers queues, fictionet_layer_tcp.Tcp.buffer_sizes vecTcpMemory tcp = ok buffers ∧
      fictionet_layer_udp.Udp.impl.config udpMem.fictionet_layer_udpmemoryMemoryInst udp = ok queues ∧
      capacities =
        { tcp_receive := buffers.receive_bytes, tcp_send := buffers.send_bytes,
          udp_entries := queues.entries, udp_payload := queues.payload_bytes }) :
    ∃ made, sockets.SocketSet.new vecTcpSocketsMemory udpMem id
        (tcp, same sockets.TcpEntry.EMPTY connections) (udp, entries) capacities = ok made ∧
      if connections.val ≤ U32.max ∧ count.val ≤ U32.max then ∃ set, made = .Ok set else made = .Err .TooManyRows := by
  obtain ⟨o, oRun, oSome⟩ := row_u32_answers connections
  obtain ⟨q, qRun, qSome⟩ := row_u32_answers count
  let t : sockets.tcp.TcpSockets Unit _ _ _ _ _ := {
    set := id, host := tcp, entries := same sockets.TcpEntry.EMPTY connections, count := 0#usize,
    receive_bytes := capacities.tcp_receive, send_bytes := capacities.tcp_send,
    now := 0#u64, due_at := core.num.U64.MAX, input := false, touched := false, called := false,
    reported := false, pending := false, epoch := 0#u64, room_given := false }
  let u : sockets.udp.UdpSockets UM UE U P Rows Addr := {
    set := id, udp, entries, count := 0#usize,
    queue_entries := capacities.udp_entries, queue_bytes := capacities.udp_payload }
  have tcpCount : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory t = ok connections :=
    thenOk (a := tcp.rows) rfl ((vec_count _).trans (congrArg ok tcpRows))
  have udpCount : sockets.udp.UdpSockets.rows udpMem u = ok count := udpRows
  have tcpMatch : sockets.tcp.TcpSockets.entries_match vecTcpSocketsMemory t = ok (true, t) := by
    unfold sockets.tcp.TcpSockets.entries_match
    refine thenOk tcpCount (thenOk (a := ((same sockets.TcpEntry.EMPTY connections).slice, alloc.vec.Vec.mk)) rfl ?_)
    change (if (same sockets.TcpEntry.EMPTY connections).slice.len != connections then _ else _) = _
    rw [same_len]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact thenOk (tcp_entries connections _ 0#usize rfl) rfl
  have udpMatch : sockets.udp.UdpSockets.entries_match udpMem u = ok (true, u) := by
    unfold sockets.udp.UdpSockets.entries_match
    refine thenOk udpCount (thenOk written ?_)
    change (if (same sockets.UdpEntry.EMPTY count).slice.len != count then _ else _) = _
    rw [same_len]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact thenOk (udp_entries count _ 0#usize rfl) (by rw [kept])
  by_cases small : connections.val ≤ U32.max ∧ count.val ≤ U32.max
  · obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp (oSome.mpr small.1)
    obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp (qSome.mpr small.2)
    refine ⟨_, socketSet_new_ok_iff.mpr ⟨t, u, t, u, connections, _, count, _, rfl, rfl, tcpMatch, udpMatch, tcpCount,
      oRun, udpCount, qRun, tcpFree, udpFree, told, rfl⟩, ?_⟩
    rw [ite_eq_left small]
    exact ⟨_, rfl⟩
  · refine ⟨_, socketSet_new_too_many_rows (tcp1 := t) (udp1 := u) rfl rfl tcpMatch udpMatch tcpCount oRun udpCount
      qRun ?_, by rw [ite_eq_right small]⟩
    by_contra both
    simp only [not_or, ← Option.isSome_iff_ne_none] at both
    exact small ⟨oSome.mp both.1, qSome.mp both.2⟩

end StackEffect
