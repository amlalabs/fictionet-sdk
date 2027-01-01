import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsOver
import StackProofs.Top.Glue.PollTcpRowSame

/-! # `add`, `remove` and `release` around a room -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

theorem row_u32_cast {at_ : Usize} {row : U32} (found : sockets.row_u32 at_ = ok (some row)) :
    (UScalar.cast .Usize row : Usize) = at_ := by
  unfold sockets.row_u32 at found
  simp only [lift, Std.bind_ok] at found
  split at found
  · cases Library.ok_inj found
  · rename_i small
    obtain rfl := Option.some.inj (Library.ok_inj found)
    apply UScalar.eq_of_val_eq
    have top : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = core.num.U32.MAX.val := u32_cast_usize_val _
    have small' : at_.val ≤ core.num.U32.MAX.val := by
      rw [← top]; exact Nat.not_lt.mp small
    have max : core.num.U32.MAX.val < 2 ^ 32 := core.num.U32.MAX.hBounds
    rw [u32_cast_usize_val, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small' max)

/-! ### A new socket -/

/-- `add_tcp` leaves a row in use as it was, whatever it answers. -/
theorem socketSet_add_tcp_frame (laws : TcpStorageLaws TcpMem) (memory : TcpMemoryLaws tcp)
    (law : SliceLawful EntriesRef EntriesMut) {slot : Usize} {ss after : Sockets}
    (sized : StackEffect.TcpTableSized tcp ss.tcp) (used : TcpEntryInUse tcp ss.tcp slot) {answer}
    {buffers} (ran : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) : TcpSlotFrame tcp slot ss.tcp after.tcp := by
  obtain ⟨_, _, _, _, grown, given, is, -⟩ := public_tcp_add_entries laws memory law sized ran
  refine (socketSet_add_tcp_same laws memory law sized used ran).frame sized ?_
  rw [is]
  rw [grown.fields] at given
  cases given <;> exact ⟨rfl, rfl, id⟩

/-! ### Leaving -/

theorem tcpSockets_remove_other (laws : TcpStorageLaws TcpMem) (memory : TcpMemoryLaws tcp)
    (law : SliceLawful EntriesRef EntriesMut)
    {slot at_ : Usize} {table after : TcpSocks} (other : slot ≠ at_)
    (ran : sockets.tcp.TcpSockets.remove tcp table at_ = ok after) : TcpSlotFrame tcp slot table after :=
  (tcpSlotFrame_steps laws memory law other).remove ran

theorem tcpSockets_release_other (laws : TcpStorageLaws TcpMem) (memory : TcpMemoryLaws tcp)
    (law : SliceLawful EntriesRef EntriesMut)
    {slot at_ : Usize} {table after : TcpSocks} (other : slot ≠ at_)
    (ran : sockets.tcp.TcpSockets.release tcp table at_ = ok after) : TcpSlotFrame tcp slot table after :=
  (tcpSlotFrame_steps laws memory law other).release ran

/-- The entry that leaves has no room. -/
theorem tcpSockets_leave_room (law : SliceLawful EntriesRef EntriesMut) {at_ : Usize} {table after : TcpSocks}
    {entries : Slice sockets.TcpEntry} {entry : sockets.TcpEntry}
    (read : (EntriesRef).as_ref table.entries = ok entries) (held : entries[at_]? = some entry)
    (ran : sockets.tcp.TcpSockets.leave tcp table at_ = ok after) : TcpNoRoom tcp at_ after := by
  unfold sockets.tcp.TcpSockets.leave at ran
  obtain ⟨_, back, read', write, kept⟩ := law table.entries
  obtain rfl := Library.ok_inj (read.symm.trans read')
  simp only [write, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut, held] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain rfl := Library.ok_inj ran
  have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries at_).symm.trans held)).1
  exact ⟨_, _, kept _ (by simp [Slice.length]), slice_set_opt_some_getElem?_self entries at_ _ inside, rfl⟩

theorem tcpSockets_free_if_settled_entry (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    (slot : Usize) {at_ : Usize} {table after : TcpSocks}
    (ran : sockets.tcp.TcpSockets.free_if_settled tcp table at_ = ok after) :
    TcpEntryRoomKept tcp slot table after := by
  unfold sockets.tcp.TcpSockets.free_if_settled at ran
  obtain ⟨⟨_, pulled⟩, pull, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨settled, _⟩, settle, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨host, -, rfl⟩ := StackEffect.tcpSockets_settle_iff.mp settle
  simp only [uncurry_apply_pair] at ran
  refine (tcpSockets_pull_reports_frame laws law slot pull).entry.trans ?_
  cases settled with
  | false => obtain rfl := Library.ok_inj ran; exact .of_same rfl
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨⟨entries, back⟩, write, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at ran
    have value : after = { pulled with
        host := host, entries := back (entriesUpdated entries at_ ({ · with state := .Free })) } := by
      unfold entriesUpdated
      cases held : entries[at_]? <;> (rw [held] at ran; exact (Library.ok_inj ran).symm)
    rw [value]
    exact .of_update law write rfl (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)

theorem tcpSockets_remove_no_room (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {at_ : Usize} {table after : TcpSocks} {entries : Slice sockets.TcpEntry} {entry : sockets.TcpEntry}
    (read : (EntriesRef).as_ref table.entries = ok entries) (held : entries[at_]? = some entry)
    (ran : sockets.tcp.TcpSockets.remove tcp table at_ = ok after) : TcpNoRoom tcp at_ after := by
  unfold sockets.tcp.TcpSockets.remove at ran
  obtain ⟨⟨outcome, host⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨host', _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, leave, ran⟩ := Library.bind_ok_inv ran
  exact (tcpSockets_leave_room law (by exact read) held leave).kept (tcpSockets_free_if_settled_entry laws law _ ran)

theorem tcpSockets_release_no_room (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {at_ : Usize} {table after : TcpSocks} {entries : Slice sockets.TcpEntry} {entry : sockets.TcpEntry}
    (read : (EntriesRef).as_ref table.entries = ok entries) (held : entries[at_]? = some entry)
    (ran : sockets.tcp.TcpSockets.release tcp table at_ = ok after) : TcpNoRoom tcp at_ after := by
  unfold sockets.tcp.TcpSockets.release at ran
  obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨ready, released⟩, call, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  have same : ready.entries = table.entries := by
    cases found with
    | none => obtain ⟨rfl, _⟩ := Library.ok_pair_inj call; rfl
    | some _ =>
      obtain ⟨⟨_, _⟩, _, call⟩ := Library.bind_ok_inv call
      simp only [uncurry_apply_pair] at call
      obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj call
      rfl
  rw [← same] at read
  cases released with
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨_, leave, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, rfl⟩ := StackEffect.tcpSockets_give_memory_back_iff.mp ran
    exact (tcpSockets_leave_room law (by exact read) held leave).kept (.of_same rfl)
  | false => exact tcpSockets_remove_no_room laws law read held ran

/-! ### The two calls of the socket set -/

theorem socketSet_remove_tcp_keeps_or_ends (laws : TcpStorageLaws TcpMem) (memory : TcpMemoryLaws tcp)
    (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan} {before after : Sockets}
    {handle : sockets.TcpHandle} {answer} (stands : TcpRoomStands tcp laws loan before.tcp)
    (ran : sockets.SocketSet.remove_tcp tcp udp before handle = ok (answer, after)) :
    TcpSlotFrame tcp loan.slot before.tcp after.tcp ∨
      (handle = loan.handle ∧ answer = .Ok () ∧
        TcpNoRoom tcp (UScalar.cast .Usize loan.handle.row) after.tcp) := by
  unfold sockets.SocketSet.remove_tcp at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
    exact .inl (.refl _ _)
  | Ok at_ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨_, removed, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    by_cases here : loan.slot = at_
    · have same := stands.row_of lookup here
      subst same
      obtain ⟨_, _, read, place, held, _⟩ := tcpSockets_row_of_ok_iff.mp lookup
      subst place
      exact .inr ⟨rfl, rfl, tcpSockets_remove_no_room laws law read held removed⟩
    · exact .inl (tcpSockets_remove_other laws memory law here removed)

theorem socketSet_release_tcp_keeps_or_ends (laws : TcpStorageLaws TcpMem) (memory : TcpMemoryLaws tcp)
    (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan} {before after : Sockets}
    {handle : sockets.TcpHandle} {answer} (stands : TcpRoomStands tcp laws loan before.tcp)
    (ran : sockets.SocketSet.release_tcp tcp udp before handle = ok (answer, after)) :
    TcpSlotFrame tcp loan.slot before.tcp after.tcp ∨
      (handle = loan.handle ∧ answer = .Ok () ∧
        TcpNoRoom tcp (UScalar.cast .Usize loan.handle.row) after.tcp) := by
  unfold sockets.SocketSet.release_tcp at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
    exact .inl (.refl _ _)
  | Ok at_ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨_, removed, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    by_cases here : loan.slot = at_
    · have same := stands.row_of lookup here
      subst same
      obtain ⟨_, _, read, place, held, _⟩ := tcpSockets_row_of_ok_iff.mp lookup
      subst place
      exact .inr ⟨rfl, rfl, tcpSockets_release_no_room laws law read held removed⟩
    · exact .inl (tcpSockets_release_other laws memory law here removed)

end StackGlue.Poll
