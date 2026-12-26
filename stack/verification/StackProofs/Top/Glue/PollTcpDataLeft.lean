import StackProofs.Effect.Sockets.TcpAbort
import StackProofs.Top.Glue.PollPublicTcpReportReadsState
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import StackProofs.Top.Glue.PollTcpRecvNone
import StackProofs.Top.Glue.PollTcpTableRanRecvSlice
import StackProofs.Top.Glue.PollTcpTableRanSendSlice
import StackProofs.Top.Glue.PollTcpTableRanSendWritten

/-! # What the calls on the data of a socket leave in the table, and the one host call they make

`recv_slice` and `consume` leave the entries and the poll count. `send_slice` leaves the poll count and takes back
the room its socket was given, when the table has given one. `send_written` does so always. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage (SliceLawful)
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
      exact (mark_input_left mark :)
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
      obtain ⟨_, stop, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj stop
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨rfl, rfl⟩
    | Ok _ =>
      obtain ⟨_, goes, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj goes
      dsimp only at run
      split at run
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, rfl⟩
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      split at run
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, rfl⟩
      obtain ⟨_, mark, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact (mark_input_left mark :)

/-- The other entries stand, and the entry of the socket loses its room when the table has given one. -/
theorem tcp_send_slice_left
    (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {data : Slice U8} {answer : core.result.Result Usize sockets.tcp.SendError} {es : Slice sockets.TcpEntry}
    {entry : sockets.TcpEntry} (selected : TcpEntryAt tcp ts h at_ entry)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es)
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ts h data = ok (answer, ts')) :
    ts'.epoch = ts.epoch ∧ ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧ (∀ j, j ≠ at_ → es'[j]? = es[j]?) ∧
      ∀ e, es[at_]? = some e → es'[at_]? = some { e with room := if ts.room_given then 0#usize else e.room } := by
  unfold sockets.tcp_data.TcpSockets.send_slice at run
  rw [selected.selected, Std.bind_ok] at run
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
        exact (mark_input_left mark :)
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, rfl⟩
  rw [left.1, left.2]
  split at drop
  · next given =>
    obtain ⟨_, back, write, rfl⟩ := StackEffect.tcpSockets_drop_room_iff.mp drop
    obtain ⟨_, _, read', write', kept⟩ := law ts.entries
    obtain rfl := Library.ok_inj (read.symm.trans read')
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (write'.symm.trans write)
    obtain ⟨_, again, here⟩ := selected.read
    obtain rfl := Library.ok_inj (read.symm.trans again)
    simp only [here, Option.map_some, given, ↓reduceIte]
    refine ⟨trivial, _, kept _ (by simp [Slice.length]), by simp [Slice.length],
      fun j ne => slice_set_opt_some_getElem?_ne es at_ j _ ne.symm, fun _ is => ?_⟩
    cases is
    exact slice_set_opt_some_getElem?_self es at_ _
      (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val es at_).symm.trans here)).1
  · next none_ =>
    cases Library.ok_inj drop
    simp only [none_]
    exact ⟨trivial, es, read, rfl, fun _ _ => rfl, fun _ here => here⟩

/-- The other entries stand, and the entry of the socket loses its room. -/
theorem tcp_send_written_left
    (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {count : Usize} {answer : core.result.Result Unit sockets.tcp.SendError} {es : Slice sockets.TcpEntry}
    {entry : sockets.TcpEntry} (selected : TcpEntryAt tcp ts h at_ entry)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es)
    (run : sockets.tcp_data.TcpSockets.send_written tcp ts h count = ok (answer, ts')) :
    ts'.epoch = ts.epoch ∧ ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧ (∀ j, j ≠ at_ → es'[j]? = es[j]?) ∧
      ∀ e, es[at_]? = some e → es'[at_]? = some { e with room := 0#usize } := by
  obtain ⟨slot, old, row, wrote, epoch⟩ : ∃ slot old, sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) ∧
      TcpEntryWritten tcp ts { ts with entries := ts'.entries } slot old { old with room := 0#usize } ∧
      ts'.epoch = ts.epoch := by
    cases TcpSendWrittenCall.of_run law run with
    | invalidHandle refused => cases Library.ok_inj (refused.symm.trans selected.selected)
    | zero other _ cleared | invalidCount other _ _ cleared | noConnection other _ _ _ _ cleared =>
      exact ⟨_, _, other.selected, by rw [← cleared.frame]; exact cleared, congrArg (·.epoch) cleared.frame⟩
    | called other _ _ _ _ _ left cleared => exact ⟨_, _, other.selected, cleared, congrArg (·.epoch) left⟩
  obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (row.symm.trans selected.selected))
  obtain ⟨_, es', read', now, here, value⟩ := wrote.table
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  refine ⟨epoch, es', now, by simp [Slice.length, value], fun j ne => ?_, fun e is => ?_⟩
  · rw [slice_getElem?_eq_val, slice_getElem?_eq_val, value,
      List.getElem?_set_ne fun same => ne (UScalar.eq_of_val_eq same.symm)]
  · obtain rfl := Option.some.inj (is.symm.trans here)
    rw [slice_getElem?_eq_val, value]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1

/-! ## The host call -/

theorem tcpWriteCalls_one {host : Tcp TM B G C O} {now : U64} {data : Slice U8} (made : tcpWriteCalls TcpMem host now at_ data = ok calls) :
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
#print axioms tcp_send_written_left

end StackGlue.Poll
