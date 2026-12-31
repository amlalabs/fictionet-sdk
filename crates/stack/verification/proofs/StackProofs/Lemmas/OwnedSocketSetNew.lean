import CoreProofs.Lemmas.Loop.For
import StackProofs.Effect.Sockets.MemoryMatches
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Lemmas.SameVec

/-! # The socket set on new entries: made exactly when both row counts fit `u32` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open SameVec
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

/-- `SocketSet::new` on `connections` and `count` new entries, over layers of as many rows that are not in use
and have the memory that their storage says, always answers: a set exactly when both counts fit `u32`, and otherwise
`TooManyRows`. The memory may be any, whose entries are written as that many new ones. -/
theorem socket_set_new_answers {TM TE B E C O UM UE U P Rows Addr : Type} {tcpMem : sockets.TcpMemory TM TE B E C O}
    {udpMem : sockets.UdpMemory UM UE U P Rows Addr} (id : U32) {connections count : Usize}
    {tcp : fictionet_layer_tcp.Tcp TM B E C O} {tcpEntries : TE} {tcpBack : Slice sockets.TcpEntry → TE}
    {udp : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE} {udpBack : Slice sockets.UdpEntry → UE}
    (tcpRows : tcpMem.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count tcp.rows =
      ok connections)
    (tcpWritten : tcpMem.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut tcpEntries =
      ok ((same sockets.TcpEntry.EMPTY connections).slice, tcpBack))
    (tcpKept : tcpBack (same sockets.TcpEntry.EMPTY connections).slice = tcpEntries)
    (udpRows : udpMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count udp.rows = ok count)
    (udpWritten : udpMem.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut udpEntries =
      ok ((same sockets.UdpEntry.EMPTY count).slice, udpBack))
    (udpKept : udpBack (same sockets.UdpEntry.EMPTY count).slice = udpEntries)
    (tcpFree : fictionet_layer_tcp.stream.Tcp.in_use tcpMem.fictionet_layer_tcpmemoryMemoryInst tcp = ok false)
    (udpFree : fictionet_layer_udp.Udp.in_use udpMem.fictionet_layer_udpmemoryMemoryInst udp = ok false)
    (tcpMemory : ∀ i : Usize, i.val < connections.val → ∃ atOpen, tcpMem.AT_OPEN = ok atOpen ∧
      fictionet_layer_tcp.Tcp.has_memory tcpMem.fictionet_layer_tcpmemoryMemoryInst tcp i = ok !atOpen)
    (udpMemory : ∀ i : Usize, i.val < count.val → ∃ atOpen sizes, udpMem.AT_OPEN = ok atOpen ∧
      fictionet_layer_udp.Udp.queue_sizes udpMem.fictionet_layer_udpmemoryMemoryInst udp i = ok (some sizes) ∧
      fictionet_layer_udp.memory.QueueSizes.none sizes = ok atOpen) :
    ∃ made, sockets.SocketSet.new tcpMem udpMem id (tcp, tcpEntries) (udp, udpEntries) = ok made ∧
      if connections.val ≤ U32.max ∧ count.val ≤ U32.max then ∃ set, made = .Ok set else made = .Err .TooManyRows := by
  obtain ⟨o, oRun, oSome⟩ := row_u32_answers connections
  obtain ⟨q, qRun, qSome⟩ := row_u32_answers count
  let t : sockets.tcp.TcpSockets TM TE B E C O := {
    set := id, host := tcp, entries := tcpEntries, count := 0#usize,
    now := 0#u64, due_at := core.num.U64.MAX, input := false, touched := false, called := false,
    reported := false, pending := false, epoch := 0#u64, room_given := false }
  let u : sockets.udp.UdpSockets UM UE U P Rows Addr := {
    set := id, udp, entries := udpEntries, count := 0#usize, leaving := 0#usize }
  have tcpCount : sockets.tcp.TcpSockets.rows tcpMem t = ok connections := thenOk (a := tcp.rows) rfl tcpRows
  have udpCount : sockets.udp.UdpSockets.rows udpMem u = ok count := udpRows
  have tcpMatch : sockets.tcp.TcpSockets.entries_match tcpMem t = ok (true, t) := by
    unfold sockets.tcp.TcpSockets.entries_match
    refine thenOk tcpCount (thenOk tcpWritten ?_)
    change (if (same sockets.TcpEntry.EMPTY connections).slice.len != connections then _ else _) = _
    rw [same_len]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact thenOk (tcp_entries connections _ 0#usize rfl) (by rw [tcpKept])
  have udpMatch : sockets.udp.UdpSockets.entries_match udpMem u = ok (true, u) := by
    unfold sockets.udp.UdpSockets.entries_match
    refine thenOk udpCount (thenOk udpWritten ?_)
    change (if (same sockets.UdpEntry.EMPTY count).slice.len != count then _ else _) = _
    rw [same_len]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact thenOk (udp_entries count _ 0#usize rfl) (by rw [udpKept])
  by_cases small : connections.val ≤ U32.max ∧ count.val ≤ U32.max
  · obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp (oSome.mpr small.1)
    obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp (qSome.mpr small.2)
    refine ⟨_, socketSet_new_ok_iff.mpr ⟨t, u, t, u, connections, _, count, _, rfl, rfl, tcpMatch, udpMatch, tcpCount,
      oRun, udpCount, qRun, tcpFree, udpFree, tcp_memory_matches_iff.mpr ⟨connections, tcpRows, tcpMemory⟩,
      udp_memory_matches_iff.mpr ⟨count, udpRows, udpMemory⟩, rfl⟩, ?_⟩
    rw [ite_eq_left small]
    exact ⟨_, rfl⟩
  · refine ⟨_, socketSet_new_too_many_rows (tcp1 := t) (udp1 := u) rfl rfl tcpMatch udpMatch tcpCount oRun udpCount
      qRun ?_, by rw [ite_eq_right small]⟩
    by_contra both
    simp only [not_or, ← Option.isSome_iff_ne_none] at both
    exact small ⟨oSome.mp both.1, qSome.mp both.2⟩

end StackEffect
