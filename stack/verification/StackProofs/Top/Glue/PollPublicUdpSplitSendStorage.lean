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
    (stands : UdpRoomStands (vecUdpSocketsMemory boot) before handle slot row pending written)
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : UdpQueue.View (vecUdpSocketsMemory boot).fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      (vecUdpSocketsMemory boot).fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay)
    {RS MS : Std.Usize}
    {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_written (vecUdpSocketsMemory boot) before st handle = ok (.Ok (), after)) :
    ∃ sliced, sockets.udp_calls.UdpSockets.send_slice (vecUdpSocketsMemory boot) before st handle written pending.to =
      ok (.Ok (), sliced) ∧ sliced.udp = after.udp ∧ sliced = { after with entries := sliced.entries } := by
  exact udpSockets_send_written_as_slice (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot) (sliceKeeps_vec _) stands view ran

theorem udpSplit_borrowed_as_slice (boot : Bootstrap) {before after} {handle : sockets.UdpHandle} {slot : Usize}
    {row : Socket (Slice Meta) (Slice U8)} {pending : sockets.udp.Pending} {written : Slice U8}
    (stands : UdpRoomStands (borrowUdpSocketsMemory boot) before handle slot row pending written)
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : UdpQueue.View (borrowUdpSocketsMemory boot).fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      (borrowUdpSocketsMemory boot).fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay)
    {RS MS : Std.Usize}
    {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_written (borrowUdpSocketsMemory boot) before st handle = ok (.Ok (), after)) :
    ∃ sliced, sockets.udp_calls.UdpSockets.send_slice (borrowUdpSocketsMemory boot) before st handle written pending.to =
      ok (.Ok (), sliced) ∧ sliced.udp = after.udp ∧ sliced = { after with entries := sliced.entries } := by
  exact udpSockets_send_written_as_slice (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot) (sliceKeeps_mutSlice _) stands view ran

end StackGlue.Poll
