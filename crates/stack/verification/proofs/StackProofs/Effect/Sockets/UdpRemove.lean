import FictionetStack.Groups.sockets_udp_UdpSockets_remove
import StackProofs.Effect.Sockets.UdpQueuesLeft
import StackProofs.Effect.Sockets.UdpRowsReused
import UdpLayer.Effect.SocketClose

/-! # `UdpSockets.remove`, the one place proofs read it

The socket is closed and its handle names nothing any more. With nothing to send its row is free at once; otherwise the
entry waits for the last datagram to go. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackGlue.Poll
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Table" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The datagrams that wait to be sent on a row. -/
def udpWaiting (row : Option (Socket U P)) : Usize := (row.map (·.tx.len)).getD 0#usize

/-- The entry of a socket that was removed from `row`. -/
def udpRemovedEntry (entry : sockets.UdpEntry) (row : Option (Socket U P)) : sockets.UdpEntry :=
  { entry with tag := 0#u64, error := none, pending := sockets.udp.Pending.NONE
               state := if udpWaiting row = 0#usize then .Free else .Leaving }

/-- `remove` at `at_`, where the table has the entries `entries`, among them `entry`, and the layer `row`. -/
structure UdpRemoved (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : Table) (at_ : Usize)
    (entries : Slice sockets.UdpEntry) (entry : sockets.UdpEntry) (row : Option (Socket U P)) (after : Table) : Prop where
  fields : after = { before with
    udp := { before.udp with rows := after.udp.rows }, entries := after.entries, count := after.count
    leaving := after.leaving }
  entriesAfter : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries =
    ok (entries.set_opt at_ (some (udpRemovedEntry entry row)))
  count : after.count.val = before.count.val - if udpWaiting row = 0#usize then 1 else 0
  leaving : after.leaving.val = before.leaving.val + if udpWaiting row = 0#usize then 0 else 1
  rowCount : (udpRowsOf udp).count after.udp.rows = (udpRowsOf udp).count before.udp.rows
  others : ∀ i, i ≠ at_ → (udpRowsOf udp).row after.udp.rows i = (udpRowsOf udp).row before.udp.rows i
  here : ∀ old, row = some old →
    ∃ next, (udpRowsOf udp).row after.udp.rows at_ = ok (some next) ∧ UdpRowReused udp (UdpQueue.closed old) next
  none_ : row = none → (udpRowsOf udp).row after.udp.rows at_ = ok none
  /-- It keeps its queues. Where rows take them at an open, it does so while a datagram waits, and has none then. -/
  queues : ∀ old next, row = some old → (udpRowsOf udp).row after.udp.rows at_ = ok (some next) →
    UdpLayerSim.SameMemory (udpMemOf udp) (UdpQueue.closed old) next ∧ (udp.AT_OPEN = ok true → udpWaiting row ≠ 0#usize) ∨
      udp.AT_OPEN = ok true ∧ UdpHasQueues udp next .NONE

/-- `remove` answers. -/
theorem udpSockets_remove_spec (layer : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (memory : UdpMemoryLaws udp) {before : Table} {at_ : Usize}
    {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (was : entries[at_]? = some entry) (readRow : (udpRowsOf udp).row before.udp.rows at_ = ok row)
    (room : before.leaving.val < Usize.max) :
    ∃ after, sockets.udp.UdpSockets.remove udp before at_ = ok after ∧
      UdpRemoved udp before at_ entries entry row after := by
  obtain ⟨seen, back, again, lent⟩ := layer.rows.1 before.udp.rows at_
  cases Library.ok_inj (readRow.symm.trans again)
  obtain ⟨seen, entriesBack, again, lentEntries, view⟩ := entriesLaw before.entries
  cases Library.ok_inj (read.symm.trans again)
  obtain ⟨more, added, one⟩ := Library.ok_of_spec (Usize.add_spec (x := before.leaving) (y := 1#usize) (by scalar_tac))
  let closing : sockets.UdpEntry :=
    { entry with tag := 0#u64, state := .Leaving, error := none, pending := sockets.udp.Pending.NONE }
  let mid : Table := { before with
    udp := { before.udp with rows := back (row.map UdpQueue.closed) }
    entries := entriesBack (entries.set_opt at_ (some closing)), leaving := more }
  obtain ⟨left, after, readLeft, freed, settled⟩ := udpSockets_free_if_settled_spec layer entriesLaw memory mid at_
  cases Library.ok_inj ((view _ (by simp [Slice.length])).symm.trans readLeft)
  have closed : (udpRowsOf udp).count mid.udp.rows = (udpRowsOf udp).count before.udp.rows ∧
      ∀ i, (udpRowsOf udp).row mid.udp.rows i =
        if i = at_ then ok (row.map UdpQueue.closed) else (udpRowsOf udp).row before.udp.rows i := by
    cases row with
    | some row => exact layer.rows.2.1 _ _ _ _ lent _
    | none =>
      simp only [mid, Option.map_none, layer.rows.2.2.2 _ _ _ lent]
      exact ⟨trivial, fun i => by split <;> simp_all⟩
  have now := (closed.2 at_).trans (ite_eq_left rfl)
  have inside := (List.getElem?_eq_some_iff.mp was).1
  refine ⟨after, ?_, ?_⟩
  · unfold sockets.udp.UdpSockets.remove
    simp only [lent, lentEntries, core.slice.Slice.get_mut, was, added, Std.bind_ok, uncurry_apply_pair]
    cases row <;> simp only [UdpQueue.close_eq, Std.bind_ok] <;> exact freed
  cases settled with
  | kept why =>
    obtain ⟨old, there, busy⟩ := why.resolve_left fun none_ =>
      none_ closing (slice_set_opt_some_getElem?_self _ _ _ inside) rfl
    cases row with
    | none => cases Library.ok_inj (now.symm.trans there)
    | some row =>
      cases Library.ok_inj (now.symm.trans there)
      have waits : ¬ udpWaiting (some row) = 0#usize := busy
      exact {
        fields := rfl
        entriesAfter := by simp only [udpRemovedEntry, waits, ↓reduceIte]; exact readLeft
        count := by simp [waits, mid]
        leaving := by simpa [waits, mid] using one
        rowCount := closed.1
        others := fun i other => (closed.2 i).trans (ite_eq_right other)
        here := fun old is => by cases is; exact ⟨_, now, .same⟩
        none_ := nofun
        queues := fun _ _ is there => by cases is; cases Library.ok_inj (now.symm.trans there); exact .inl ⟨.refl _, fun _ => waits⟩ }
  | freed found _ idle settled left =>
    cases Option.some.inj ((slice_set_opt_some_getElem?_self _ _ _ inside).symm.trans found)
    have waits : udpWaiting row = 0#usize := by
      cases row with
      | none => rfl
      | some row => exact idle (UdpQueue.closed row) now
    have reused := settled.reused idle
    exact {
      fields := by rw [settled.fields]
      entriesAfter := by
        rw [left]
        congr 1
        apply Slice.ext
        simp only [Slice.set_opt_val_eq, list_set_opt_some, List.set_set, udpRemovedEntry, waits, ↓reduceIte, closing]
      count := by simp [waits, mid, Library.usize_saturating_sub_val]
      leaving := by simp [waits, mid, Library.usize_saturating_sub_val, one]
      rowCount := reused.count.trans closed.1
      others := fun i other => (settled.others other).trans ((closed.2 i).trans (ite_eq_right other))
      here := fun old is => by cases is; exact reused.some_ _ _ now
      none_ := fun is => by cases is; exact reused.none_ _ now
      queues := fun _ _ is there => by
        cases is
        by_cases gives : udp.AT_OPEN = ok true
        · exact .inr ⟨gives, settled.bare gives now rfl waits there⟩
        · obtain ⟨_, old, same_⟩ := (settled.left layer.rows at_ _ there nofun).resolve_right fun has => gives has.1
          cases Library.ok_inj (now.symm.trans old)
          exact .inl ⟨same_, fun has => absurd has gives⟩ }

end StackEffect
