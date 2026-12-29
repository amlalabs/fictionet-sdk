import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets
import StackProofs.Top.Glue.PollPublicUdpLifecycleAddScan
import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeAdd

/-! # Why `add_udp` found no place

A scan that ends with no handle passed every row that a handle can name, and each was taken before the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "EntriesLaw" => SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
  udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst

/-- `add_udp` can give out no handle for `slot`: a socket has its entry, or datagrams wait in its send queue, or it was
given out as often as a generation counts. -/
def UdpSlotTaken (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) (slot : Usize) : Prop :=
  ∃ entries entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries ∧
    entries[slot]? = some entry ∧ (entry.state = .Named ∨
      (∃ row, (udpRowsOf udp).row table.udp.rows slot = ok (some row) ∧ 0#usize < row.tx.len) ∨
      ¬ entry.generation < core.num.U32.MAX)

/-- The two tables have the same row and the same entry at `slot`. -/
def UdpSlotSame (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) (slot : Usize) : Prop :=
  (udpRowsOf udp).row after.udp.rows slot = (udpRowsOf udp).row before.udp.rows slot ∧
    ∃ old new, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old ∧
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new ∧ new[slot]? = old[slot]?

theorem UdpSlotTaken.back {before after : UdpSocks} {slot : Usize} (taken : UdpSlotTaken udp after slot)
    (same : UdpSlotSame udp before after slot) : UdpSlotTaken udp before slot := by
  obtain ⟨row, old, new, read, read', entry⟩ := same
  obtain ⟨_, e, seen, at_, why⟩ := taken
  cases Library.ok_inj (read'.symm.trans seen)
  exact ⟨old, e, read, entry.symm.trans at_, by rwa [row] at why⟩

private theorem set_other {entries : Slice sockets.UdpEntry} {at_ slot : Usize} (other : at_ ≠ slot)
    (entry : sockets.UdpEntry) : (entries.set_opt at_ (some entry))[slot]? = entries[slot]? := by
  rw [slice_getElem?_eq_val, slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_some]
  exact List.getElem?_set_ne fun is => other (UScalar.eq_of_val_eq is)

private theorem reclaim_same (rows : RowsLawful (udpRowsOf udp)) (entriesLaw : EntriesLaw) {before mid : UdpSocks}
    {at_ slot : Usize} (ran : sockets.udp.UdpSockets.free_if_settled udp before at_ = ok mid) (other : at_ ≠ slot) :
    UdpSlotSame udp before mid slot := by
  obtain ⟨old, _, read, _, _⟩ := entriesLaw before.entries
  cases found : old[at_]? with
  | none =>
    obtain rfl := udpSockets_reclaim_no_entry read found ran
    exact ⟨rfl, old, old, read, read, rfl⟩
  | some entry =>
    obtain ⟨_, _, branch⟩ := udpSockets_reclaim_exact rows entriesLaw read found ran
    cases branch with
    | kept _ same => subst same; exact ⟨rfl, old, old, read, read, rfl⟩
    | freed _ _ _ now _ each =>
      exact ⟨(each slot).trans (ite_eq_right other.symm), old, _, read, now, set_other other _⟩

/-- A place the scan passed was taken before it was looked at. -/
private theorem reclaim_taken (rows : RowsLawful (udpRowsOf udp)) (entriesLaw : EntriesLaw) {before mid : UdpSocks}
    {slot : Usize} (ran : sockets.udp.UdpSockets.free_if_settled udp before slot = ok mid)
    {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    (readMid : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref mid.entries = ok entries)
    (found : entries[slot]? = some entry) (why : entry.state ≠ .Free ∨ ¬ entry.generation < core.num.U32.MAX) :
    UdpSlotTaken udp before slot := by
  obtain ⟨old, _, read, _, _⟩ := entriesLaw before.entries
  cases was : old[slot]? with
  | none =>
    obtain rfl := udpSockets_reclaim_no_entry read was ran
    cases Library.ok_inj (read.symm.trans readMid)
    cases was.symm.trans found
  | some e =>
    obtain ⟨row, readRow, branch⟩ := udpSockets_reclaim_exact rows entriesLaw read was ran
    refine ⟨old, e, read, was, ?_⟩
    cases branch with
    | kept reason same =>
      subst same
      cases Library.ok_inj (read.symm.trans readMid)
      cases was.symm.trans found
      rcases why with used | spent
      · rcases reason with stays | waits
        · refine .inl ?_
          cases state : entry.state with
          | Named => rfl
          | Free => exact (used state).elim
          | Leaving => exact (stays state).elim
        · cases row with
          | none => exact (lt_irrefl _ waits).elim
          | some row => exact .inr (.inl ⟨row, readRow, waits⟩)
      · exact .inr (.inr spent)
    | freed _ _ _ now =>
      cases Library.ok_inj (now.symm.trans readMid)
      rw [slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_some,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at found
      cases found
      exact .inr (.inr (why.resolve_left fun used => used rfl))

/-- **Every row a handle can name was taken**, when the scan found no place. -/
theorem UdpAddScan.full (rows : RowsLawful (udpRowsOf udp)) (entriesLaw : EntriesLaw) {capacity start : Usize}
    {before after : UdpSocks} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (scan : UdpAddScan udp capacity before start answer after) (none_ : answer = .Err ()) {row : U32}
    (inside : (UScalar.cast .Usize row : Usize) < capacity)
    (ahead : start.val ≤ (UScalar.cast .Usize row : Usize).val) :
    UdpSlotTaken udp before (UScalar.cast .Usize row) := by
  induction scan with
  | end_ finished => exact (finished (Nat.lt_of_le_of_lt ahead inside)).elim
  | @passed _ _ _ _ at_ _ _ _ advance reclaim read fields _ ih =>
    obtain ⟨entries, _, readMid, found, why, readNext⟩ := read
    by_cases here : at_ = UScalar.cast .Usize row
    · subst here
      exact reclaim_taken rows entriesLaw reclaim readMid found why
    · refine ((ih none_ ?_).back ⟨congrArg (fun table => (udpRowsOf udp).row table.udp.rows _) fields, entries,
        entries, readMid, readNext, rfl⟩).back (reclaim_same rows entriesLaw reclaim here)
      have apart := mt UScalar.eq_of_val_eq here
      have next := UScalar.add_equiv at_ 1#usize
      rw [advance] at next
      have next := next.2.1
      change _ = at_.val + 1 at next
      omega
  | @unrepresentable _ _ _ _ at_ _ _ _ _ _ advance reclaim width mint _ ih =>
    have here : at_ ≠ UScalar.cast .Usize row := (row_u32_none width row).symm
    obtain ⟨entries, _, readMid, _, _, _, _, now⟩ := mint.slots
    refine ((ih none_ ?_).back ⟨congrArg (fun table => (udpRowsOf udp).row table.udp.rows _) mint.fields, entries, _,
      readMid, now, set_other here _⟩).back (reclaim_same rows entriesLaw reclaim here)
    have apart := mt UScalar.eq_of_val_eq here
    have next := UScalar.add_equiv at_ 1#usize
    rw [advance] at next
    have next := next.2.1
    change _ = at_.val + 1 at next
    omega
  | returned => cases none_

/-- The handle's row is one the search looked at. -/
theorem UdpAddScan.inside {capacity start : Usize} {before after : UdpSocks}
    {answer : core.result.Result sockets.UdpHandle sockets.Full} (scan : UdpAddScan udp capacity before start answer after)
    {h : sockets.UdpHandle} (given : answer = .Ok h) : start.val ≤ h.row.val ∧ h.row.val < capacity.val := by
  induction scan with
  | end_ => cases given
  | passed _ advance _ _ _ _ ih | unrepresentable _ advance _ _ _ _ ih =>
    obtain ⟨least, most⟩ := ih given
    rw [Library.add_val advance] at least
    exact ⟨Nat.le_of_succ_le least, most⟩
  | returned inside _ width =>
    cases given
    have place := congrArg UScalar.val (row_u32_cast_back width)
    rw [u32_cast_usize_val] at place
    exact ⟨place.le, place ▸ inside⟩

#print axioms UdpAddScan.full
#print axioms UdpAddScan.inside

end StackGlue.Poll
