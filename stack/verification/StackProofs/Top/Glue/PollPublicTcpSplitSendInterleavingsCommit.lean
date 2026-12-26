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
count past the room is refused, and any other count is taken. The octets taken are the
first ones the caller left in the room. -/
theorem TcpRoomStands.commit (laws : TcpStorageLaws TcpMem) (entries : SliceLawful EntriesRef EntriesMut)
    {loan : TcpRoomLoan} {table : TcpSocks} (wf : TcpSendRingsWf laws table)
    (stands : TcpRoomStands tcp laws loan table) (count : Usize) :
    ∃ answer after conn conn',
      sockets.tcp_data.TcpSockets.send_written tcp table loan.handle count = ok (answer, after) ∧
      (TcpRows).row table.host.rows loan.slot = ok (some conn) ∧
      (TcpRows).row after.host.rows loan.slot = ok (some conn') ∧
      TcpRoomOver tcp loan after ∧
      (answer = .Ok () ↔ count.val ≤ loan.written.length) ∧
      (answer = .Err .InvalidCount ↔ loan.written.length < count.val) ∧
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
    refine ⟨_, _, conn, conn, ran, read, by rw [cleared.frame]; exact read, over, by simp, by simp,
      .inr ⟨.inl rfl, rfl⟩⟩
  by_cases past : loan.written.length < count.val
  · obtain ⟨after', ran', cleared⟩ :=
      tcpSockets_send_written_invalid_count entries selected zero (.inr (by rw [length]; exact past))
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ran')
    exact ⟨_, _, conn, conn, ran, read, by rw [cleared.frame]; exact read, over, by simp [Nat.not_le.mpr past],
      by simp [past], .inr ⟨.inr ⟨_, rfl⟩, rfl⟩⟩
  have fits := Nat.not_lt.mp past
  have free := run.free
  have short : count.val ≤ ((bufLaw laws).view conn.send_buffer.storage).length - conn.send_buffer.len.val := by
    have whole := run.whole
    unfold tcpFirstRun at whole
    omega
  have live : TcpEntryLive entry conn := ⟨by rw [generation]; exact opened, owned, by
    rcases sending.state with state | state | state | state <;> (rw [state]; simp)⟩
  obtain ⟨_, ran'⟩ := (tcpSockets_send_written_taken_iff laws entries wf selected zero).mpr
    ⟨epoch.trans stands.epoch.symm, by rw [length]; exact fits, conn, read, live, sending, short⟩
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans ran')
  obtain ⟨slot, _, conn', conn'', other, read', now, _, counted⟩ := call.accepted laws wf zero
  obtain rfl : slot = loan.slot := UScalar.eq_of_val_eq (other.row.trans selected.row.symm)
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
  exact ⟨_, _, conn, conn'', ran, read, now, over, by simp [fits], by simp [fits],
    .inl ⟨rfl, zero, counted, by rw [counted.accepted, run.tail fits]⟩⟩

end StackGlue.Poll
