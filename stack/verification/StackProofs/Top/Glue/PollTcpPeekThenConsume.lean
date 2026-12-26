import StackProofs.Effect.Sockets.TcpConsume
import StackProofs.Effect.Sockets.TcpPeekSlice
import StackProofs.Top.Glue.PollCopyRuns
import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain
import StackProofs.Top.Glue.PollPublicTcpSplitSendRoom

/-! # `consume` takes what `peek_slice` showed

Wherever the ready octets cross the end of the receive buffer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- Counting octets of a named socket as shown keeps its handle and its connection, and the count
is read back. -/
private theorem shown_written_reads (law : SliceLawful EntriesRef EntriesMut) {table after : TcpSocks}
    {handle : sockets.TcpHandle} {slot count : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
    (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
    (named : sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Ok nm))
    (wrote : StackEffect.TcpShownWritten tcp slot count table after) :
    sockets.tcp.TcpSockets.row_of tcp after handle = ok (.Ok slot) ∧
      sockets.tcp_data.TcpSockets.recv_name tcp after slot = ok (.Ok nm) ∧
      sockets.tcp_data.TcpSockets.shown_at tcp after slot = ok count := by
  obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of row
  obtain ⟨entries, back, write, at_, written⟩ := tcpEntry_write law selected { entry with shown := count }
  obtain ⟨entries', back', write', rfl⟩ := wrote
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (write.symm.trans write')
  rw [at_, Option.map_some]
  obtain ⟨old, new, readOld, readNew, _, atNew, _⟩ := written.other
  obtain ⟨_, readOld', atOld⟩ := selected.read
  obtain rfl := Library.ok_inj (readOld.symm.trans readOld')
  refine ⟨(written.row_of rfl handle).trans row, ?_, ?_⟩
  · rw [← named]
    unfold sockets.tcp_data.TcpSockets.recv_name sockets.tcp.TcpSockets.name_at
    simp only [readOld, readNew, Std.bind_ok, core.slice.Slice.get, atNew, atOld]
  · rw [StackEffect.tcpSockets_shown_at_eq readNew, atNew]
    rfl

/-- The count `peek_slice` returned is taken by a `consume` right after it, never refused. For
`count ≠ 0`, `peek_slice` copied the first `count` ready octets of both runs of `handle`'s
connection, `consume` lowers `handle`'s shown count by `count`, and `ReceiveRead` of `count` runs
on `handle`'s connection. (That the TCP layer answers `.Received count` under its row invariants
is proved in `tcpSockets_consume_after_peek_slice_received`.) -/
theorem tcpSockets_consume_after_peek_slice (law : SliceLawful EntriesRef EntriesMut) {table after next : TcpSocks}
    {handle : sockets.TcpHandle} {out written : Slice U8} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.RecvError}
    (peeked : sockets.tcp_data.TcpSockets.peek_slice tcp table handle out = ok (.Ok count, after, written))
    (ran : sockets.tcp_data.TcpSockets.consume tcp after handle count = ok (answer, next)) :
    answer = .Ok () ∧ (count ≠ 0#usize → ∃ slot nm first second said shownAfter mid,
      sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot) ∧
      sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Ok nm) ∧
      stream.Tcp.readable TcpMem table.host nm = ok (first, second) ∧
      count.val = min out.length (first.length + second.length) ∧
      written.val = (first.val ++ second.val).take count.val ++ out.val.drop count.val ∧
      Tcp.host_call TcpMem table.host table.now (.ReceiveRead nm count) = ok (said, next.host) ∧
      sockets.tcp_data.TcpSockets.shown_at tcp after slot = ok shownAfter ∧
      StackEffect.TcpShownWritten tcp slot (core.num.Usize.saturating_sub shownAfter count) after mid ∧
      next = { mid with host := next.host, due_at := 0#u64, input := true, touched := true }) := by
  have peek := StackEffect.tcpSockets_peek_slice_effect.mp peeked
  have take := StackEffect.tcpSockets_consume_effect.mp ran
  generalize asked : (core.result.Result.Ok count : core.result.Result Usize sockets.tcp.RecvError) = shownAnswer at peek
  cases peek with
  | badHandle | noConnection => cases asked
  | @noneReady _ _ _ _ said row named =>
    cases said with
    | Err _ => cases asked
    | Ok _ =>
      cases asked
      cases take with
      | badHandle row' => cases Library.ok_inj (row.symm.trans row')
      | noConnection row' named' =>
        cases Library.ok_inj (row.symm.trans row')
        cases Library.ok_inj (named.symm.trans named')
      | zero => exact ⟨rfl, fun some_ => absurd rfl some_⟩
      | tooMany _ _ _ _ _ past => exact absurd (.inl (Nat.zero_le _)) past
      | taken _ _ some_ => exact absurd rfl some_
  | @copied slot shown _ nm first second _ _ row named runs some_ copy showed raised =>
    cases asked
    obtain ⟨count', written', copy', counted, bytes⟩ := observed_copy_runs first second out
    cases Library.ok_inj (copy.symm.trans copy')
    obtain ⟨rowAfter, namedAfter, left_, shownAfter, enough, hostAfter, nowAfter⟩ :
        sockets.tcp.TcpSockets.row_of tcp after handle = ok (.Ok slot) ∧
        sockets.tcp_data.TcpSockets.recv_name tcp after slot = ok (.Ok nm) ∧
        ∃ left_, sockets.tcp_data.TcpSockets.shown_at tcp after slot = ok left_ ∧ count.val ≤ left_.val ∧
          after.host = table.host ∧ after.now = table.now := by
      split at raised
      · obtain ⟨rowAfter, namedAfter, shownAfter⟩ := shown_written_reads law row named raised
        exact ⟨rowAfter, namedAfter, _, shownAfter, le_rfl, by rw [raised.frame], by rw [raised.frame]⟩
      · cases raised
        exact ⟨row, named, _, showed, by omega, rfl, rfl⟩
    cases take with
    | badHandle row' => cases Library.ok_inj (rowAfter.symm.trans row')
    | noConnection row' named' =>
      cases Library.ok_inj (rowAfter.symm.trans row')
      cases Library.ok_inj (namedAfter.symm.trans named')
    | zero _ _ none_ => exact ⟨rfl, fun some_ => absurd none_ some_⟩
    | tooMany row' named' runs' _ showed' past =>
      cases Library.ok_inj (rowAfter.symm.trans row')
      cases Library.ok_inj (namedAfter.symm.trans named')
      rw [hostAfter] at runs'
      cases Library.ok_inj (runs.symm.trans runs')
      cases Library.ok_inj (shownAfter.symm.trans showed')
      exact absurd (.inr ⟨enough, by omega⟩) past
    | @taken _ shownTake _ _ _ _ _ mid row' named' _ _ _ showed' _ wroteMid called =>
      cases Library.ok_inj (rowAfter.symm.trans row')
      cases Library.ok_inj (namedAfter.symm.trans named')
      rw [hostAfter, nowAfter] at called
      exact ⟨rfl, fun _ => ⟨slot, nm, first, second, _, shownTake, mid,
        row, named, runs, counted, bytes, called, showed', wroteMid, rfl⟩⟩

#print axioms tcpSockets_consume_after_peek_slice

end StackGlue.Poll
