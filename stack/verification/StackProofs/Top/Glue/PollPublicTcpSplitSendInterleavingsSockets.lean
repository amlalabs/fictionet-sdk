import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsOver

/-! # `add`, `remove` and `release` around a room -/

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

/-- A place past the rows a handle can name. -/
theorem row_u32_none {at_ : Usize} (found : sockets.row_u32 at_ = ok none) (row : U32) :
    (UScalar.cast .Usize row : Usize) ≠ at_ := by
  unfold sockets.row_u32 at found
  simp only [lift, Std.bind_ok] at found
  split at found
  · rename_i large
    intro same
    have top : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = core.num.U32.MAX.val := u32_cast_usize_val _
    have large' : core.num.U32.MAX.val < at_.val := by rw [← top]; exact large
    have value := congrArg UScalar.val same
    rw [u32_cast_usize_val] at value
    have max : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
    have small : row.val < 2 ^ 32 := row.hBounds
    omega
  · cases Library.ok_inj found

/-- `add` leaves the entry of a row as it was, or names that row with no room. -/
private theorem add_loop_entry (law : SliceLawful EntriesRef EntriesMut) (set : U32) (rows : Usize) (row : U32) :
    ∀ (entries : TE) (held at_ : Usize) (out : core.result.Result sockets.TcpHandle sockets.Full × TE × Usize),
      sockets.tcp.TcpSockets.add_loop tcp entries held set rows at_ = ok out →
      ∀ before : TcpSocks, before.entries = entries →
        TcpEntryRoomKept tcp (UScalar.cast .Usize row) before { before with entries := out.2.1 } ∨
        ∃ named slice entry, out.1 = .Ok named ∧ named.row = row ∧ (EntriesRef).as_ref out.2.1 = ok slice ∧
          slice[(UScalar.cast .Usize row : Usize)]? = some entry ∧ entry.room = 0#usize := by
  apply sockets.tcp.TcpSockets.add_loop.fixpoint_induct tcp set rows
    (motive := fun loop => ∀ entries held at_ out, loop entries held at_ = ok out →
      ∀ before : TcpSocks, before.entries = entries →
        TcpEntryRoomKept tcp (UScalar.cast .Usize row) before { before with entries := out.2.1 } ∨
        ∃ named slice entry, out.1 = .Ok named ∧ named.row = row ∧ (EntriesRef).as_ref out.2.1 = ok slice ∧
          slice[(UScalar.cast .Usize row : Usize)]? = some entry ∧ entry.room = 0#usize)
  · exact Loop.answers_admissible3 _
  · intro loop ih entries held at_ out run before same
    dsimp only at run
    split at run
    · obtain ⟨slice, back, read, write, kept⟩ := law entries
      simp only [write, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut] at run
      rw [← same] at write
      have onward : ∀ {f : sockets.TcpEntry → sockets.TcpEntry} {next : TE},
          next = back (entriesUpdated slice at_ f) →
          ((UScalar.cast .Usize row : Usize) = at_ → ∀ e, (f e).room = e.room ∧ (f e).room_epoch = e.room_epoch ∧
            (f e).tag = e.tag ∧ (f e).opened = e.opened) →
          ∀ {held}, (do let at1 ← at_ + 1#usize; loop next held at1) = ok out →
          TcpEntryRoomKept tcp (UScalar.cast .Usize row) before { before with entries := out.2.1 } ∨
          ∃ named slice entry, out.1 = .Ok named ∧ named.row = row ∧ (EntriesRef).as_ref out.2.1 = ok slice ∧
            slice[(UScalar.cast .Usize row : Usize)]? = some entry ∧ entry.room = 0#usize := by
        intro f next stored keep held run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        have one : TcpEntryRoomKept tcp (UScalar.cast .Usize row) before { before with entries := next } :=
          .of_update law write stored keep
        rcases ih _ _ _ _ run { before with entries := next } rfl with rest | named
        · exact .inl (one.trans rest)
        · exact .inr named
      cases held_ : slice[at_]? with
      | none =>
        rw [held_] at run
        exact onward (f := id) (by unfold entriesUpdated; rw [held_]) (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) run
      | some entry =>
        rw [held_] at run
        obtain ⟨free, _, run⟩ := Library.bind_ok_inv run
        have skip : back (slice.set_opt at_ (some entry)) = back (entriesUpdated slice at_ id) := by
          unfold entriesUpdated; rw [held_]; rfl
        cases free with
        | false => exact onward (f := id) skip (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) run
        | true =>
          simp only [↓reduceIte] at run
          split at run
          · obtain ⟨generation, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨tag, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨found, place, run⟩ := Library.bind_ok_inv run
            let fresh : sockets.TcpEntry :=
              { sockets.TcpEntry.EMPTY with tag := tag, generation := generation, state := .Named }
            have stored : back (slice.set_opt at_ (some fresh)) =
                back (entriesUpdated slice at_ (fun _ => fresh)) := by
              unfold entriesUpdated; rw [held_]
            cases found with
            | none => exact onward (f := fun _ => fresh) stored (fun here => (row_u32_none place row here).elim) run
            | some found =>
              obtain rfl := Library.ok_inj run
              have here := row_u32_cast place
              by_cases ours : found = row
              · subst ours
                have inside := (List.getElem?_eq_some_iff.mp
                  ((slice_getElem?_eq_val slice at_).symm.trans held_)).1
                refine .inr ⟨_, _, fresh, rfl, rfl, kept _ (by simp [Slice.length]), ?_,
                  by simp [fresh, sockets.TcpEntry.EMPTY]⟩
                rw [here]
                exact slice_set_opt_some_getElem?_self slice at_ fresh inside
              · refine .inl (.of_update law write stored (fun same => (ours ?_).elim))
                apply UScalar.eq_of_val_eq
                rw [← u32_cast_usize_val found, ← u32_cast_usize_val row, here, same]
          · exact onward (f := id) skip (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) run
    · obtain rfl := Library.ok_inj run
      exact .inl (.of_same same.symm)

/-- `add` keeps a room that stands, or names its row again and leaves no room there. -/
theorem tcpSockets_add_keeps_or_names (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan}
    (place : loan.slot = UScalar.cast .Usize loan.handle.row) {table after : TcpSocks} {answer}
    (ran : sockets.tcp.TcpSockets.add tcp table = ok (answer, after)) :
    TcpSlotFrame tcp loan.slot table after ∨
      ∃ named, answer = .Ok named ∧ named.row = loan.handle.row ∧ TcpRoomOver tcp loan after := by
  unfold sockets.tcp.TcpSockets.add at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨said, entries, held⟩, loop, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  rcases add_loop_entry law _ _ loan.handle.row _ _ _ _ loop table rfl with
    kept | ⟨named, _, _, rfl, row, read, at_, none⟩
  · exact .inl ⟨⟨place ▸ kept, rfl, id, id⟩, .of_rows rfl⟩
  · exact .inr ⟨named, rfl, row, .of_entry read at_ none⟩

/-! ### Leaving -/

theorem tcpSockets_leave_other (law : SliceLawful EntriesRef EntriesMut) {slot at_ : Usize} {table after : TcpSocks}
    (other : slot ≠ at_) (ran : sockets.tcp.TcpSockets.leave tcp table at_ = ok after) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp.TcpSockets.leave at ran
  obtain ⟨⟨entries, back⟩, write, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at ran
  obtain ⟨stored, wrote, ran⟩ := Library.bind_ok_inv ran
  have value : stored = back (entriesUpdated entries at_ fun e =>
      { e with tag := 0#u64, state := .Leaving, opened := none, room := 0#usize }) := by
    unfold entriesUpdated
    cases held : entries[at_]? <;> (rw [held] at wrote; exact (Library.ok_inj wrote).symm)
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain rfl := Library.ok_inj ran
  exact ⟨⟨.of_update law write value (fun here => (other here).elim), rfl, id, fun _ => rfl⟩, .of_rows rfl⟩

theorem tcpSockets_free_if_settled_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot at_ : Usize} {table after : TcpSocks} (other : slot ≠ at_)
    (ran : sockets.tcp.TcpSockets.free_if_settled tcp table at_ = ok after) : TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp.TcpSockets.free_if_settled at ran
  obtain ⟨⟨_, pulled⟩, pull, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨settled, host⟩, settle, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  refine (tcpSockets_pull_reports_frame laws law slot pull).trans ?_
  have kept := tcpSettle_other laws other settle
  cases settled with
  | false => obtain rfl := Library.ok_inj ran; exact .of_host kept rfl rfl id id
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨⟨entries, back⟩, write, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at ran
    have value : after = { pulled with
        host := host, entries := back (entriesUpdated entries at_ ({ · with state := .Free })) } := by
      unfold entriesUpdated
      cases held : entries[at_]? <;> (rw [held] at ran; exact (Library.ok_inj ran).symm)
    rw [value]
    exact ⟨⟨.of_update law write rfl (fun here => (other here).elim), rfl, id, id⟩, kept⟩

theorem tcpSockets_remove_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot at_ : Usize} {table after : TcpSocks} (other : slot ≠ at_)
    (ran : sockets.tcp.TcpSockets.remove tcp table at_ = ok after) : TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp.TcpSockets.remove at ran
  obtain ⟨⟨outcome, host⟩, aborted, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨host', _⟩, same, rest⟩ := Library.bind_ok_inv ran
  obtain rfl : host' = host := by cases outcome <;> exact (Library.ok_pair_inj same).1.symm
  simp only [uncurry_apply_pair] at rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, leave, rest⟩ := Library.bind_ok_inv rest
  have left := tcpSockets_leave_other law other leave
  refine TcpSlotFrame.trans ?_ (left.trans (tcpSockets_free_if_settled_other laws law other rest))
  exact .of_host (tcpAbortAt_other laws other aborted) rfl rfl id id

theorem tcpSockets_release_other (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {slot at_ : Usize} {table after : TcpSocks} (other : slot ≠ at_)
    (ran : sockets.tcp.TcpSockets.release tcp table at_ = ok after) : TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp.TcpSockets.release at ran
  obtain ⟨found, named, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨ready, released⟩, call, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  have first : TcpSlotFrame tcp slot table ready := by
    cases found with
    | none => exact (Library.ok_pair_inj call).1 ▸ .refl slot _
    | some connection =>
      have row : connection.row = at_ := by
        unfold sockets.tcp.TcpSockets.name_at at named
        obtain ⟨_, _, named⟩ := Library.bind_ok_inv named
        obtain ⟨held, _, named⟩ := Library.bind_ok_inv named
        cases held with
        | none => cases Library.ok_inj named
        | some entry =>
          dsimp only at named
          cases opened : entry.opened with
          | none => rw [opened] at named; cases Library.ok_inj named
          | some _ => rw [opened] at named; obtain rfl := Option.some.inj (Library.ok_inj named); rfl
      obtain ⟨⟨_, host⟩, called, call⟩ := Library.bind_ok_inv call
      simp only [uncurry_apply_pair] at call
      obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj call
      exact .of_host (tcpHostCall_other laws (call := .Release connection)
        (fun here => other (Eq.trans here row)) called) rfl rfl id id
  cases released with
  | true =>
    simp only [↓reduceIte] at ran
    have left := tcpSockets_leave_other law other ran
    refine first.trans (TcpSlotFrame.trans ?_ left)
    exact .of_host (.of_rows rfl) rfl rfl id id
  | false => exact first.trans (tcpSockets_remove_other laws law other ran)

/-- The entry that leaves has no room. -/
theorem tcpSockets_leave_room (law : SliceLawful EntriesRef EntriesMut) {at_ : Usize} {table after : TcpSocks}
    {entries : Slice sockets.TcpEntry} {entry : sockets.TcpEntry}
    (read : (EntriesRef).as_ref table.entries = ok entries) (held : entries[at_]? = some entry)
    (ran : sockets.tcp.TcpSockets.leave tcp table at_ = ok after) :
    ∃ slice left, (EntriesRef).as_ref after.entries = ok slice ∧ slice[at_]? = some left ∧ left.room = 0#usize := by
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
  obtain ⟨⟨settled, host⟩, _, ran⟩ := Library.bind_ok_inv ran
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

theorem tcpSockets_remove_over (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {loan : TcpRoomLoan} {table after : TcpSocks} {entries : Slice sockets.TcpEntry} {entry : sockets.TcpEntry}
    (read : (EntriesRef).as_ref table.entries = ok entries)
    (held : entries[(UScalar.cast .Usize loan.handle.row : Usize)]? = some entry)
    (ran : sockets.tcp.TcpSockets.remove tcp table (UScalar.cast .Usize loan.handle.row) = ok after) :
    TcpRoomOver tcp loan after := by
  unfold sockets.tcp.TcpSockets.remove at ran
  obtain ⟨⟨outcome, host⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨host', _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, leave, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨slice, left, read', at_, none⟩ := tcpSockets_leave_room law (by exact read) held leave
  obtain ⟨_, _, read'', at_', room, _⟩ := tcpSockets_free_if_settled_entry laws law _ ran slice left read' at_
  exact .of_entry read'' at_' (room.trans none)

theorem tcpSockets_release_over (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    {loan : TcpRoomLoan} {table after : TcpSocks} {entries : Slice sockets.TcpEntry} {entry : sockets.TcpEntry}
    (read : (EntriesRef).as_ref table.entries = ok entries)
    (held : entries[(UScalar.cast .Usize loan.handle.row : Usize)]? = some entry)
    (ran : sockets.tcp.TcpSockets.release tcp table (UScalar.cast .Usize loan.handle.row) = ok after) :
    TcpRoomOver tcp loan after := by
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
    obtain ⟨_, _, read', at_, none⟩ := tcpSockets_leave_room law (by exact read) held ran
    exact .of_entry read' at_ none
  | false => exact tcpSockets_remove_over laws law read held ran

/-! ### The two calls of the socket set -/

theorem socketSet_remove_tcp_keeps_or_ends (laws : TcpStorageLaws TcpMem)
    (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan} {before after : Sockets}
    {handle : sockets.TcpHandle} {answer} (stands : TcpRoomStands tcp laws loan before.tcp)
    (ran : sockets.SocketSet.remove_tcp tcp udp before handle = ok (answer, after)) :
    TcpSlotFrame tcp loan.slot before.tcp after.tcp ∨
      (handle = loan.handle ∧ answer = .Ok () ∧ TcpRoomOver tcp loan after.tcp) := by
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
      exact .inr ⟨rfl, rfl, tcpSockets_remove_over laws law read held removed⟩
    · exact .inl (tcpSockets_remove_other laws law here removed)

theorem socketSet_release_tcp_keeps_or_ends (laws : TcpStorageLaws TcpMem)
    (law : SliceLawful EntriesRef EntriesMut) {loan : TcpRoomLoan} {before after : Sockets}
    {handle : sockets.TcpHandle} {answer} (stands : TcpRoomStands tcp laws loan before.tcp)
    (ran : sockets.SocketSet.release_tcp tcp udp before handle = ok (answer, after)) :
    TcpSlotFrame tcp loan.slot before.tcp after.tcp ∨
      (handle = loan.handle ∧ answer = .Ok () ∧ TcpRoomOver tcp loan after.tcp) := by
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
      exact .inr ⟨rfl, rfl, tcpSockets_release_over laws law read held removed⟩
    · exact .inl (tcpSockets_release_other laws law here removed)

end StackGlue.Poll
