import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsData
import StackProofs.Top.Glue.PollPublicTcpSplitSendExpiry

/-! # How a room ends in the socket table

CLOSE, ABORT, remove, release, a copied SEND and `send_written` on the room's own handle
each leave the entry without a room, or refuse the handle. `add` may name the row again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- An entry with no room on the handle's row, whatever tag it has now. -/
theorem TcpRoomOver.of_entry {loan : TcpRoomLoan} {table : TcpSocks} {entries : Slice sockets.TcpEntry}
    {entry : sockets.TcpEntry} (read : (EntriesRef).as_ref table.entries = ok entries)
    (at_ : entries[(UScalar.cast .Usize loan.handle.row : Usize)]? = some entry) (none : entry.room = 0#usize) :
    TcpRoomOver tcp loan table := by
  by_cases tag : entry.tag = loan.handle.tag
  · exact .noRoom (slot := UScalar.cast .Usize loan.handle.row) (entry := entry)
      ⟨tcpSockets_row_of_ok_iff.mpr ⟨entries, entry, read, rfl, at_, tag⟩, u32_cast_usize_val _,
        ⟨entries, read, at_⟩, tag⟩ none
  · refine .refused (tcpSockets_row_of_err_of_ne read fun found here same => tag ?_)
    obtain rfl := Option.some.inj (at_.symm.trans here)
    exact same

theorem TcpEntryAt.slot_eq {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} (selected : TcpEntryAt tcp table handle slot entry) :
    slot = UScalar.cast .Usize handle.row :=
  UScalar.eq_of_val_eq (selected.row.trans (u32_cast_usize_val _).symm)

/-- A handle that selects a row which is not the loan's is another handle's, and one that
selects the loan's row with the loan's tag is the same. -/
theorem TcpRoomStands.row_of {laws : TcpStorageLaws TcpMem} {loan : TcpRoomLoan} {table : TcpSocks}
    (stands : TcpRoomStands tcp laws loan table) {handle : sockets.TcpHandle} {at_ : Usize}
    (found : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok at_)) (same : loan.slot = at_) :
    handle = loan.handle := by
  obtain ⟨entry, selected, _⟩ := stands.entry
  obtain ⟨entries, read, at_s⟩ := selected.read
  obtain ⟨entries', entry', read', place, at', tag⟩ := tcpSockets_row_of_ok_iff.mp found
  obtain rfl := Library.ok_inj (read.symm.trans read')
  subst same
  obtain rfl := Option.some.inj (at_s.symm.trans at')
  have row : handle.row = loan.handle.row := by
    apply UScalar.eq_of_val_eq
    rw [← u32_cast_usize_val handle.row, ← place, selected.row]
  cases handle
  have tag' := selected.tag.symm.trans tag
  cases held : loan.handle
  rw [held] at row tag'
  simp only at row tag'
  rw [row, tag']

theorem TcpRoomStands.other {laws : TcpStorageLaws TcpMem} {loan : TcpRoomLoan} {table : TcpSocks}
    (stands : TcpRoomStands tcp laws loan table) {handle : sockets.TcpHandle} (other : handle ≠ loan.handle) :
    ∀ at_, sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok at_) → loan.slot ≠ at_ :=
  fun _ found same => other (stands.row_of found same)

theorem TcpSendWrittenCall.over {loan : TcpRoomLoan} {before after : TcpSocks} {count : Usize} {answer}
    (call : TcpSendWrittenCall tcp before loan.handle count answer after) : TcpRoomOver tcp loan after := by
  cases call with
  | invalidHandle refused => exact .refused refused
  | zero selected _ cleared | invalidCount selected _ _ cleared | noConnection selected _ _ _ _ cleared =>
    exact .noRoom (cleared.selects selected rfl) rfl
  | called selected _ _ _ _ _ left cleared =>
    have at_ := cleared.selects selected rfl
    have now := TcpEntryAt.of_entries (after := after) (by rfl) at_
    exact .noRoom now rfl

theorem tcpSockets_close_over (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan}
    {table after : TcpSocks} (ran : sockets.tcp_calls.TcpSockets.close tcp table loan.handle = ok (.Ok (), after)) :
    TcpRoomOver tcp loan after := by
  unfold sockets.tcp_calls.TcpSockets.close at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at ran
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of lookup
    obtain ⟨dropped, drop, cleared⟩ := tcpSockets_drop_room_at law selected
    simp only [core.result.Result.Insts.CoreOpsTry.branch, drop, Std.bind_ok] at ran
    have ended : after.entries = dropped.entries → TcpRoomOver tcp loan after :=
      fun same => .noRoom ((cleared.selects selected rfl).of_entries same) rfl
    obtain ⟨⟨outcome, host⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases outcome with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact ended rfl
    | some outcome =>
      obtain ⟨⟨host', gone⟩, _, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair] at ran
      cases gone with
      | true => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact ended rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at ran
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
        exact ended rfl

theorem tcpSockets_abort_over (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan}
    {table after : TcpSocks} (ran : sockets.tcp_calls.TcpSockets.abort tcp table loan.handle = ok (.Ok (), after)) :
    TcpRoomOver tcp loan after := by
  unfold sockets.tcp_calls.TcpSockets.abort at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at ran
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of lookup
    obtain ⟨dropped, drop, cleared⟩ := tcpSockets_drop_room_at law selected
    simp only [core.result.Result.Insts.CoreOpsTry.branch, drop, Std.bind_ok] at ran
    have ended : after.entries = dropped.entries → TcpRoomOver tcp loan after :=
      fun same => .noRoom ((cleared.selects selected rfl).of_entries same) rfl
    obtain ⟨⟨outcome, host⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨⟨host', reset⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases reset with
    | true =>
      simp only [↓reduceIte, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
      exact ended rfl
    | false => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact ended rfl

/-- A copied SEND gives the room up while one is given, also when it copies nothing. -/
theorem tcpSockets_send_slice_over (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan}
    {table after : TcpSocks} {data : Slice U8} {answer} (given : table.room_given = true)
    (ran : sockets.tcp_data.TcpSockets.send_slice tcp table loan.handle data = ok (answer, after)) :
    TcpRoomOver tcp loan after := by
  unfold sockets.tcp_data.TcpSockets.send_slice at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refused lookup
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of lookup
    obtain ⟨dropped, drop, cleared⟩ := tcpSockets_drop_room_at law selected
    simp only [given, ↓reduceIte, drop, Std.bind_ok] at ran
    have ended : after.entries = dropped.entries → TcpRoomOver tcp loan after :=
      fun same => .noRoom ((cleared.selects selected rfl).of_entries same) rfl
    obtain ⟨⟨said, host⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases said with
    | Ok _ =>
      dsimp only at ran
      split at ran
      · simp only [sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at ran
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
        exact ended rfl
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact ended rfl
    | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact ended rfl

end StackGlue.Poll
