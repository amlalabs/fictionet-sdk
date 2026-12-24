import StackProofs.Top.Glue.PollPublicTcpReportReads
import StackProofs.Top.Glue.PollTcpRecvNone
import StackProofs.Top.Glue.PollTcpTableRanRecvSlice
import StackProofs.Top.Glue.PollTcpTableRanSendSlice

/-! # What `send_slice`, `recv_slice` and `consume` leave in the table, and the one host call they make

`recv_slice` and `consume` leave the entries and the poll count. `send_slice` leaves the poll count and takes back
the room its socket was given, when the table has given one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle} {at_ : Usize}
  {calls : List (TcpSettleCall × TcpSettleAnswer)}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-! ## The entries -/

private theorem mark_input_left (run : sockets.tcp.TcpSockets.mark_input tcp ts = ok ts') :
    ts'.entries = ts.entries ∧ ts'.epoch = ts.epoch := by
  cases Library.ok_inj ((StackEffect.tcpSockets_mark_input_eq ts).symm.trans run)
  exact ⟨rfl, rfl⟩

private theorem read_into_left {out written : Slice U8} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.read_into tcp ts at_ out = ok (answer, ts', written)) :
    ts'.entries = ts.entries ∧ ts'.epoch = ts.epoch := by
  unfold sockets.tcp_data.TcpSockets.read_into at run
  obtain ⟨⟨said, host, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases said with
  | Err _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_pair_inj run).2
    exact ⟨rfl, rfl⟩
  | Ok given =>
    obtain ⟨_, owes⟩ := given
    change (if owes = true then _ else _) = _ at run
    split at run
    · obtain ⟨_, mark, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_pair_inj run).2
      exact mark_input_left mark
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_pair_inj run).2
      exact ⟨rfl, rfl⟩

theorem tcp_recv_slice_left {out written : Slice U8} {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp ts h out = ok (answer, ts', written)) :
    ts'.entries = ts.entries ∧ ts'.epoch = ts.epoch := by
  unfold sockets.tcp_data.TcpSockets.recv_slice at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_pair_inj run).2
    exact ⟨rfl, rfl⟩
  | Ok at_ =>
    obtain ⟨ready, _, run⟩ := Library.bind_ok_inv run
    cases ready with
    | true => exact read_into_left run
    | false =>
      obtain ⟨more, _, run⟩ := Library.bind_ok_inv run
      cases more with
      | true =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_pair_inj run).2
        exact ⟨rfl, rfl⟩
      | false =>
        rcases tcp_recv_none_cases run with ⟨-, -, rfl, -⟩ | ⟨-, into⟩
        · exact ⟨rfl, rfl⟩
        · exact read_into_left into

theorem tcp_consume_left {count : Usize} {answer : core.result.Result Unit sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.consume tcp ts h count = ok (answer, ts')) :
    ts'.entries = ts.entries ∧ ts'.epoch = ts.epoch := by
  unfold sockets.tcp_data.TcpSockets.consume at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl⟩
  | Ok at_ =>
    obtain ⟨looked, _, run⟩ := Library.bind_ok_inv run
    cases looked with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨rfl, rfl⟩
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
      split at run
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, rfl⟩
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      split at run
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, rfl⟩
      obtain ⟨_, mark, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact mark_input_left mark

/-- The room of the socket is taken back, or the socket is unknown, or the table has given no room. -/
theorem tcp_send_slice_left
    (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {data : Slice U8} {answer : core.result.Result Usize sockets.tcp.SendError}
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ts h data = ok (answer, ts')) :
    ts'.epoch = ts.epoch ∧
      (ts'.entries = ts.entries ∧ (sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ()) ∨ ts.room_given = false) ∨
        ∃ slot entry dropped, TcpEntryAt tcp ts h slot entry ∧
          TcpEntryWritten tcp ts dropped slot entry { entry with room := 0#usize } ∧ dropped.host = ts.host ∧
          ts'.entries = dropped.entries) := by
  unfold sockets.tcp_data.TcpSockets.send_slice at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, .inl ⟨rfl, .inl row⟩⟩
  | Ok at_ =>
    obtain ⟨ts1, drop, run⟩ := Library.bind_ok_inv run
    have left : ts'.entries = ts1.entries ∧ ts'.epoch = ts1.epoch := by
      obtain ⟨⟨said, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      cases said with
      | Err _ =>
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, rfl⟩
      | Ok _ =>
        dsimp only at run
        split at run
        · obtain ⟨_, mark, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact mark_input_left mark
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact ⟨rfl, rfl⟩
    split at drop
    · obtain ⟨entry, selected⟩ : ∃ entry, TcpEntryAt tcp ts h at_ entry := by
        rcases tcpEntryAt_or_refused law ts h with refused | ⟨slot, entry, selected⟩
        · cases Library.ok_inj (row.symm.trans refused)
        · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (row.symm.trans selected.selected))
          exact ⟨entry, selected⟩
      obtain ⟨entries, back, write, here, written⟩ := tcpEntry_write law selected { entry with room := 0#usize }
      obtain ⟨_, _, write', rfl⟩ := StackEffect.tcpSockets_drop_room_iff.mp drop
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (write.symm.trans write')
      rw [here, Option.map_some] at left
      exact ⟨left.2, .inr ⟨_, _, _, selected, written, rfl, left.1⟩⟩
    · next none_ =>
      obtain rfl := Library.ok_inj drop
      exact ⟨left.2, .inl ⟨left.1, .inr (Bool.eq_false_iff.mpr none_)⟩⟩

/-! ## The host call -/

theorem tcpWriteCalls_one {host : Tcp TM B G C O} {data : Slice U8} (made : tcpWriteCalls TcpMem host at_ data = ok calls) :
    calls = [] ∨ ∃ who len taken, calls = [(.inl (.SendWritten who len false, taken), .inl (.Taken, []))] := by
  unfold tcpWriteCalls at made
  obtain ⟨⟨said, _⟩, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨place, _, made⟩ := Library.bind_ok_inv made
  cases said with
  | Err _ => exact .inl (Library.ok_inj made).symm
  | Ok _ =>
    dsimp only at made
    split at made
    · exact .inl (Library.ok_inj made).symm
    · cases place with
      | none => exact .inl (Library.ok_inj made).symm
      | some _ => exact .inr ⟨_, _, _, (Library.ok_inj made).symm⟩

theorem tcpReadIntoCalls_one {laws : TcpLayerTopInv.TcpStorageLaws TcpMem} {out : Slice U8}
    (made : tcpReadIntoCalls tcp laws ts at_ out = ok calls) :
    calls = [] ∨ ∃ who count data answer, calls = [(.inl (.ReceiveRead who count, data), .inl answer)] := by
  unfold tcpReadIntoCalls at made
  obtain ⟨⟨said, _⟩, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨place, _, made⟩ := Library.bind_ok_inv made
  cases said with
  | Err _ => exact .inl (Library.ok_inj made).symm
  | Ok _ =>
    dsimp only at made
    split at made
    · exact .inl (Library.ok_inj made).symm
    · cases place with
      | none => exact .inl (Library.ok_inj made).symm
      | some _ => exact .inr ⟨_, _, _, _, (Library.ok_inj made).symm⟩

#print axioms tcp_recv_slice_left
#print axioms tcp_consume_left
#print axioms tcp_send_slice_left

end StackGlue.Poll
