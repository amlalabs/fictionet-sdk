import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets
import StackProofs.Top.Glue.PollPublicUdpTableAdd

/-! # The entries over `add_udp`

A scan frees the settled entries it passes, and a table that grows has one free entry more. Then `add_udp` names one
free entry, or it finds none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Of the entries a handle can name, some whose closed socket had settled are free now, there may be new ones, and no
other changed. -/
def UdpEntriesFreed (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop :=
  ∀ old, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old →
    ∃ new, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new ∧
      ∀ row : U32, new.val[row.val]? = old.val[row.val]? ∨ (∃ e, old.val[row.val]? = some e ∧ e.state = .Leaving ∧
        new.val[row.val]? = some { e with state := .Free }) ∨
        old.val[row.val]? = none ∧ new.val[row.val]? = some sockets.UdpEntry.EMPTY

theorem UdpEntriesFreed.refl (table : UdpSocks) : UdpEntriesFreed udp table table :=
  fun old read => ⟨old, read, fun _ => .inl rfl⟩

theorem UdpEntriesFreed.trans {a b c : UdpSocks} (first : UdpEntriesFreed udp a b)
    (second : UdpEntriesFreed udp b c) : UdpEntriesFreed udp a c := by
  intro old read
  obtain ⟨mid, readMid, one⟩ := first old read
  obtain ⟨new, readNew, two⟩ := second mid readMid
  refine ⟨new, readNew, fun row => ?_⟩
  rcases two row with same | ⟨e, was, leaving, now⟩ | ⟨was, now⟩
  · rw [same]; exact one row
  · rcases one row with same | ⟨_, _, _, freed⟩ | ⟨_, fresh⟩
    · exact .inr (.inl ⟨e, same ▸ was, leaving, now⟩)
    · cases Option.some.inj (was.symm.trans freed); cases leaving
    · cases Option.some.inj (was.symm.trans fresh); simp [sockets.UdpEntry.EMPTY] at leaving
  · rcases one row with same | ⟨_, _, _, freed⟩ | ⟨_, fresh⟩
    · exact .inr (.inr ⟨same ▸ was, now⟩)
    · cases was.symm.trans freed
    · cases was.symm.trans fresh

private theorem UdpTableGrown.freed {before after : UdpSocks} {more : Bool}
    (grown : UdpTableGrown udp before after more) : UdpEntriesFreed udp before after := by
  intro old read
  obtain ⟨new, now, is⟩ := grown.storage.entries old read
  refine ⟨new, now, fun row => ?_⟩
  rw [is]
  rcases Nat.lt_or_ge row.val old.val.length with inside | past
  · exact .inl (List.getElem?_append_left inside)
  · rw [List.getElem?_append_right past, List.getElem?_eq_none_iff.mpr past, List.getElem?_replicate]
    split
    · exact .inr (.inr ⟨rfl, rfl⟩)
    · exact .inl rfl

private theorem reclaim_freed (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {before after : UdpSocks} {slot : Usize}
    (ran : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after) : UdpEntriesFreed udp before after := by
  intro old read
  cases at_ : old[slot]? with
  | none =>
    unfold sockets.udp.UdpSockets.free_if_settled sockets.udp.UdpSockets.leaving at ran
    simp only [read, Std.bind_ok, core.slice.Slice.get, at_, Bool.false_eq_true, ↓reduceIte] at ran
    obtain rfl := Library.ok_inj ran
    exact UdpEntriesFreed.refl _ old read
  | some entry =>
    obtain ⟨_, _, branch⟩ := udpSockets_reclaim_exact rows entriesLaw read at_ ran
    cases branch with
    | kept _ same => rw [same]; exact UdpEntriesFreed.refl _ old read
    | freed leaving _ _ now =>
      refine ⟨_, now, fun row => ?_⟩
      rw [Slice.set_opt_val_eq, list_set_opt_some]
      by_cases is : slot.val = row.val
      · rw [← is]
        exact .inr (.inl ⟨entry, at_, leaving, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1⟩)
      · exact .inl (List.getElem?_set_ne is)

/-- What `add_udp` did to the entries: it freed some, and then named the entry of the handle it answers. -/
inductive UdpAddEntries (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks) :
    core.result.Result sockets.UdpHandle sockets.Full → UdpSocks → Prop where
  | full {after} (freed : UdpEntriesFreed udp before after) : UdpAddEntries udp before (.Err ()) after
  | named {mid after slot generation handle} (freed : UdpEntriesFreed udp before mid)
      (width : sockets.row_u32 slot = ok (some handle.row))
      (mint : UdpSlotMint udp mid after slot generation handle.tag) : UdpAddEntries udp before (.Ok handle) after

theorem UdpAddEntries.of_freed {before mid after : UdpSocks}
    {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (first : UdpEntriesFreed udp before mid) (rest : UdpAddEntries udp mid answer after) :
    UdpAddEntries udp before answer after := by
  cases rest with
  | full freed => exact .full (first.trans freed)
  | named freed width mint => exact .named (first.trans freed) width mint

private theorem UdpAddScan.entries (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {capacity start : Usize} {before after : UdpSocks}
    {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (scan : UdpAddScan udp capacity before start answer after) : UdpAddEntries udp before answer after := by
  induction scan with
  | end_ => exact .full (.refl _)
  | passed _ _ reclaim read _ _ ih =>
    obtain ⟨_, _, readMid, _, _, readNext⟩ := read
    refine .of_freed ((reclaim_freed rows entriesLaw reclaim).trans fun old read => ?_) ih
    cases Library.ok_inj (readMid.symm.trans read)
    exact ⟨_, readNext, fun _ => .inl rfl⟩
  | unrepresentable _ _ reclaim width mint _ ih =>
    refine .of_freed ((reclaim_freed rows entriesLaw reclaim).trans fun old read => ?_) ih
    obtain ⟨_, _, readMid, _, _, _, _, now⟩ := mint.slots
    cases Library.ok_inj (readMid.symm.trans read)
    refine ⟨_, now, fun row => .inl ?_⟩
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    exact List.getElem?_set_ne fun is =>
      row_u32_none width row (UScalar.eq_of_val_eq ((u32_cast_usize_val row).trans is.symm))
  | returned _ reclaim width mint => exact .named (reclaim_freed rows entriesLaw reclaim) width mint

theorem UdpTableAdd.entries (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {capacity more : Usize} {before after : UdpSocks}
    {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (add : UdpTableAdd udp capacity before more answer after) : UdpAddEntries udp before answer after := by
  cases add with
  | free scan => exact scan.entries rows entriesLaw
  | full scan _ same =>
    cases scan.entries rows entriesLaw with
    | full freed => exact .full (freed.trans same.freed)
  | made scan _ grown _ _ last =>
    cases scan.entries rows entriesLaw with
    | full freed => exact .of_freed (freed.trans grown.freed) (last.entries rows entriesLaw)

#print axioms UdpTableAdd.entries

end StackGlue.Poll
