import StackProofs.Top.Glue.PollPublicUdpSplitSendPublic
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice

/-! # The split calls on owned and on borrowed memory

The storage laws hold of both, and storage written back as it was is the same storage.
So a refused `send_room` gives back the very table it was given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM TE B G C O : Type}

/-- Writing back the entry that is there changes nothing. -/
theorem udpList_set_opt_same {α : Type} (l : List α) (i : Nat) : l.set_opt i l[i]? = l := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih => cases i <;> simp_all

/-- The rows of a slice give the same storage back when the row read is written back. -/
theorem udpRows_keep {T S : Type} (r : core.convert.AsRef S (Slice T)) (m : core.convert.AsMut S (Slice T))
    (lawful : SliceLawful r m) (keeps : SliceKeeps m) (t : S) (i : Usize) (o : Option T) (back : Option T → S)
    (ran : (layer.Rows.Blanket r m).row_mut t i = ok (o, back)) : back o = t := by
  obtain ⟨s, b, _, mutable, _⟩ := lawful t
  simp [layer.Rows.Blanket.row_mut, mutable, core.slice.Slice.get_mut] at ran
  obtain ⟨rfl, rfl⟩ := ran
  have same_ : s.set_opt i s[i]? = s := by
    apply Slice.ext
    rw [Slice.set_opt_val_eq]
    exact udpList_set_opt_same s.val i.val
  show b (s.set_opt i s[i]?) = t
  rw [same_]
  exact keeps _ _ _ mutable

section Refused

variable {UM UE U P Rows Addr : Type}

theorem udpSockets_send_room_refused_eq {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : ∀ t i o back, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t i
      = ok (o, back) → back o = t)
    {before : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {why : sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → sockets.udp.UdpSockets UM UE U P Rows Addr}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (.Err why, back)) (returned) :
    back returned = before := by
  unfold sockets.udp_calls.UdpSockets.send_room at ran
  obtain ⟨r, _, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    rfl
  | Ok slot =>
    dsimp only at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨entry?, _, ran⟩ := Library.bind_ok_inv ran
    cases entry? with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      rfl
    | some entry =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨o, rowBack⟩, mutRow, ran⟩ := Library.bind_ok_inv ran
    have same_ : { before with udp := { before.udp with rows := rowBack o } } = before := by
      rw [rows _ _ _ _ mutRow]
    simp only [uncurry_apply_pair] at ran
    cases o with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact same_
    | some row =>
      obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
      cases found with
      | Err _ =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact same_
      | Ok ends =>
        obtain ⟨loc, rem, check⟩ := ends
        obtain ⟨b, _, ran⟩ := Library.bind_ok_inv ran
        cases b
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        obtain ⟨b1, _, ran⟩ := Library.bind_ok_inv ran
        cases b1
        rotate_left
        · simp only [↓reduceIte] at ran
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          exact same_
        all_goals
          simp only [Bool.false_eq_true, ↓reduceIte] at ran
          obtain ⟨placed, _, ran⟩ := Library.bind_ok_inv ran
          cases placed with
          | none =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
            exact same_
          | some place =>
            dsimp only at ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            cases (Prod.mk.inj (Library.ok_inj ran)).1

end Refused

theorem udpSplit_owned_observed (boot : Bootstrap)
    {before after : EgressState R MB D TM Unit TE (alloc.vec.Vec sockets.UdpEntry) B G C O (alloc.vec.Vec Meta)
      (alloc.vec.Vec U8) (alloc.vec.Vec (Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8))) UdpAddresses}
    (call : NativeUdpSplitSend (vecUdpSocketsMemory boot) before after) :
    call.Observation ∧ UdpSplitSendKeeps (vecUdpSocketsMemory boot) before after := by
  exact ⟨call.observed (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot),
    call.keeps (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)⟩

theorem udpSplit_borrowed_observed (boot : Bootstrap)
    {before after : EgressState R MB D TM Unit TE (Slice sockets.UdpEntry) B G C O (Slice Meta) (Slice U8)
      (Slice (Socket (Slice Meta) (Slice U8))) UdpAddresses}
    (call : NativeUdpSplitSend (borrowUdpSocketsMemory boot) before after) :
    call.Observation ∧ UdpSplitSendKeeps (borrowUdpSocketsMemory boot) before after := by
  exact ⟨call.observed (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot),
    call.keeps (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)⟩

theorem udpSplit_owned_refused (boot : Bootstrap) {before} {handle : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {why : sockets.udp.UdpSendError} {back}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room (vecUdpSocketsMemory boot) before st handle len to_ =
      ok (.Err why, back)) (returned) : back returned = before := by
  exact udpSockets_send_room_refused_eq (udpRows_keep _ _ (sliceLawful_vec _) (sliceKeeps_vec _)) ran returned

theorem udpSplit_borrowed_refused (boot : Bootstrap) {before} {handle : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {why : sockets.udp.UdpSendError} {back}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room (borrowUdpSocketsMemory boot) before st handle len to_ =
      ok (.Err why, back)) (returned) : back returned = before := by
  exact udpSockets_send_room_refused_eq (udpRows_keep _ _ (sliceLawful_mutSlice _) (sliceKeeps_mutSlice _)) ran returned

theorem udpSplit_owned_as_slice (boot : Bootstrap) {before after} {handle : sockets.UdpHandle} {slot : Usize}
    {row : Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)} {pending : sockets.udp.Pending} {written : Slice U8}
    {to_ : sockets.udp.UdpTo}
    (stands : UdpRoomStands (vecUdpSocketsMemory boot) before handle slot row pending written) {RS MS : Std.Usize}
    {st : fictionet_stack.Stack RS MS} {entry : sockets.UdpEntry}
    (named : UdpSplitEntryAt (vecUdpSocketsMemory boot) before handle slot entry)
    (current : udpSendEnds (vecUdpSocketsMemory boot) before st entry.df_mode row to_ pending.len =
      ok (.Ok (pending.local, pending.remote, pending.source))) (port : to_.remote.port = pending.port)
    (held : pending.source = .Unspecified ∨ udpStackHolds st pending.local = true)
    (ran : sockets.udp_calls.UdpSockets.send_written (vecUdpSocketsMemory boot) before handle = ok (.Ok (), after)) :
    ∃ sliced, sockets.udp_calls.UdpSockets.send_slice (vecUdpSocketsMemory boot) before st handle written to_ =
      ok (.Ok (), sliced) ∧ sliced.udp = after.udp ∧ sliced = { after with entries := sliced.entries } := by
  exact udpSockets_send_written_as_slice (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot) (sliceKeeps_vec _) stands
    named current port held ran

theorem udpSplit_borrowed_as_slice (boot : Bootstrap) {before after} {handle : sockets.UdpHandle} {slot : Usize}
    {row : Socket (Slice Meta) (Slice U8)} {pending : sockets.udp.Pending} {written : Slice U8}
    {to_ : sockets.udp.UdpTo}
    (stands : UdpRoomStands (borrowUdpSocketsMemory boot) before handle slot row pending written) {RS MS : Std.Usize}
    {st : fictionet_stack.Stack RS MS} {entry : sockets.UdpEntry}
    (named : UdpSplitEntryAt (borrowUdpSocketsMemory boot) before handle slot entry)
    (current : udpSendEnds (borrowUdpSocketsMemory boot) before st entry.df_mode row to_ pending.len =
      ok (.Ok (pending.local, pending.remote, pending.source))) (port : to_.remote.port = pending.port)
    (held : pending.source = .Unspecified ∨ udpStackHolds st pending.local = true)
    (ran : sockets.udp_calls.UdpSockets.send_written (borrowUdpSocketsMemory boot) before handle = ok (.Ok (), after)) :
    ∃ sliced, sockets.udp_calls.UdpSockets.send_slice (borrowUdpSocketsMemory boot) before st handle written to_ =
      ok (.Ok (), sliced) ∧ sliced.udp = after.udp ∧ sliced = { after with entries := sliced.entries } := by
  exact udpSockets_send_written_as_slice (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (sliceKeeps_mutSlice _) stands named current port held ran

end StackGlue.Poll
