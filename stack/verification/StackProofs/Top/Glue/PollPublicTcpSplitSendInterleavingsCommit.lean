import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsOwn
import StackProofs.Top.Glue.PollPublicTcpSplitSendReadback

/-! # `send_written` while the room stands -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)
open TcpLayerTopDataRing (ringBytes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- `send_written` for a room that still stands. It returns. Zero gives the room up, a
count past the room is refused, and any other count is taken unless the sequence numbers
are used up. The octets taken are the first ones the caller left in the room. -/
theorem TcpRoomStands.commit (laws : TcpStorageLaws TcpMem) (entries : SliceLawful EntriesRef EntriesMut)
    {loan : TcpRoomLoan} {table : TcpSocks} (wf : TcpSendRingsWf laws table)
    (stands : TcpRoomStands tcp laws loan table) (count : Usize) :
    ∃ answer after conn conn',
      sockets.tcp_data.TcpSockets.send_written tcp table loan.handle count = ok (answer, after) ∧
      (TcpRows).row table.host.rows loan.slot = ok (some conn) ∧
      (TcpRows).row after.host.rows loan.slot = ok (some conn') ∧
      TcpRoomOver tcp loan after ∧
      (answer = .Ok () ↔ count = 0#usize ∨ (count.val ≤ loan.written.length ∧ TcpSendSequenceRoom laws conn)) ∧
      (answer = .Err .InvalidCount ↔ loan.written.length < count.val) ∧
      (answer ≠ .Err .InvalidHandle ∧ answer ≠ .Err .WouldBlock) ∧
      ((answer = .Ok () ∧ count ≠ 0#usize ∧
          TcpConnTaken laws conn conn' (TcpLayerStepClock.effNow table.host table.now) count ∧
          ringBytes (bufLaw laws) conn'.send_buffer =
            ringBytes (bufLaw laws) conn.send_buffer ++ loan.written.val.take count.val) ∨
        ((count = 0#usize ∨ ∃ e, answer = .Err e) ∧ conn'.send_buffer = conn.send_buffer)) := by
  obtain ⟨entry, selected, opened, length, epoch⟩ := stands.entry
  obtain ⟨conn, read, generation, owned, sending, run⟩ := stands.row
  obtain ⟨answer, after, ran, call⟩ := tcpSockets_send_written_returns laws entries wf loan.handle count
  have over := call.over
  by_cases zero : count = 0#usize
  · subst zero
    obtain ⟨after', ran', cleared⟩ := tcpSockets_send_written_zero entries selected
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ran')
    refine ⟨_, _, conn, conn, ran, read, by rw [cleared.frame]; exact read, over, by simp, by simp, by simp,
      .inr ⟨.inl rfl, rfl⟩⟩
  by_cases past : loan.written.length < count.val
  · obtain ⟨after', ran', cleared⟩ :=
      tcpSockets_send_written_invalid_count entries selected zero (.inr (by rw [length]; exact past))
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ran')
    refine ⟨_, _, conn, conn, ran, read, by rw [cleared.frame]; exact read, over, ?_, by simp [past], by simp,
      .inr ⟨.inr ⟨_, rfl⟩, rfl⟩⟩
    have no : ¬ count.val ≤ loan.written.length := Nat.not_le.mpr past
    simp [zero, no]
  have fits := Nat.not_lt.mp past
  have free := run.free
  have short : count.val ≤ ((bufLaw laws).view conn.send_buffer.storage).length - conn.send_buffer.len.val := by
    have whole := run.whole
    unfold tcpFirstRun at whole
    omega
  have live : TcpEntryLive entry conn := ⟨by rw [generation]; exact opened, owned, by
    rcases sending.1 with state | state <;> (rw [state]; simp)⟩
  have taken : answer = .Ok () ↔ TcpSendSequenceRoom laws conn := by
    have decided := tcpSockets_send_written_taken_iff laws entries wf selected zero
    constructor
    · rintro rfl
      obtain ⟨_, _, conn', read', _, takes⟩ := decided.mp ⟨_, ran⟩
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
      exact takes.sequence
    · intro sequence
      obtain ⟨_, ran'⟩ := decided.mpr ⟨epoch.trans stands.epoch.symm, by rw [length]; exact fits, conn, read, live,
        ⟨sending.1.elim (fun h => .inr (.inr (.inl h))) (fun h => .inr (.inr (.inr h))), sending.2, sequence, short⟩⟩
      exact (Library.ok_pair_inj (ran.symm.trans ran')).1
  have said : answer = .Ok () ∨ answer = .Err .InvalidState := by
    cases call with
    | invalidHandle refused => cases Library.ok_inj (refused.symm.trans selected.selected)
    | zero _ none _ => exact (zero none).elim
    | invalidCount other _ past' _ =>
      obtain rfl : _ = loan.slot := UScalar.eq_of_val_eq (other.row.trans selected.row.symm)
      obtain ⟨_, one, at_⟩ := selected.read
      obtain ⟨_, two, at_'⟩ := other.read
      obtain rfl := Library.ok_inj (one.symm.trans two)
      obtain rfl := Option.some.inj (at_.symm.trans at_')
      rcases past' with stale | short
      · exact (stale (epoch.trans stands.epoch.symm)).elim
      · rw [length] at short; exact (past short).elim
    | noConnection => exact .inr rfl
    | @called _ _ _ _ said _ _ _ _ _ _ _ _ => cases said <;> first | exact .inl rfl | exact .inr rfl
  have iffs : (answer = .Ok () ↔ count = 0#usize ∨ (count.val ≤ loan.written.length ∧ TcpSendSequenceRoom laws conn)) ∧
      (answer = .Err .InvalidCount ↔ loan.written.length < count.val) ∧
      (answer ≠ .Err .InvalidHandle ∧ answer ≠ .Err .WouldBlock) := by
    refine ⟨by rw [taken]; simp [zero, fits], ?_, ?_⟩ <;> rcases said with rfl | rfl <;> simp [past]
  by_cases accepted : answer = .Ok ()
  · subst accepted
    obtain ⟨slot, _, conn', conn'', other, read', now, _, counted⟩ := call.accepted laws wf zero
    obtain rfl : slot = loan.slot := UScalar.eq_of_val_eq (other.row.trans selected.row.symm)
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
    exact ⟨_, after, conn, conn'', ran, read, now, over, iffs.1, iffs.2.1, iffs.2.2,
      .inl ⟨rfl, zero, counted, by rw [counted.accepted, run.tail fits]⟩⟩
  · obtain rfl := said.resolve_left accepted
    have present : ∃ conn', (TcpRows).row after.host.rows loan.slot = ok (some conn') := by
      rcases call.host laws wf with same | ⟨slot, _, _, other, _, wrote⟩
      · exact ⟨conn, by rw [same]; exact read⟩
      · obtain rfl : slot = loan.slot := UScalar.eq_of_val_eq (other.row.trans selected.row.symm)
        obtain ⟨_, conn', _, now, _⟩ := wrote.row
        exact ⟨conn', now⟩
    obtain ⟨conn', now⟩ := present
    obtain ⟨conn'', was, same⟩ := call.refused_holds_nothing laws wf (.inr ⟨_, rfl⟩) now
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans was))
    exact ⟨_, after, conn, conn', ran, read, now, over, iffs.1, iffs.2.1, iffs.2.2, .inr ⟨.inr ⟨_, rfl⟩, same⟩⟩

end StackGlue.Poll
