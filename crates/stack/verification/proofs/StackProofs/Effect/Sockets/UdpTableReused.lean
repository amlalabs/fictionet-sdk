import StackProofs.Effect.Sockets.UdpFit
import StackProofs.Effect.Sockets.UdpRowsReused
import StackProofs.Effect.Sockets.UdpSwept
import StackProofs.Top.Glue.PollPublicUdpTableGrown

/-! # What becomes of a table's free places

At the end of a poll and at an open, closed sockets leave their rows, a free row gets other queues, and the table may have
one place more. `UdpTableReused` is what all of it is to the rest of the table: a socket that a handle names, or that has
something to send, stays as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackGlue.Poll UdpLayerTop

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Table" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `row` is bound to nothing and has nothing to send, on queues of a size that a socket can have. -/
def UdpRowBare (udp : sockets.UdpMemory UM UE U P Rows Addr) (row : Socket U P) : Prop :=
  ∃ sizes, SizesFit sizes ∧ UdpLayerSim.UnboundRow (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst sizes row

theorem UdpRowReused.bare {row next : Socket U P} (reused : UdpRowReused udp row next) (bare : UdpRowBare udp row) :
    UdpRowBare udp next := by
  obtain ⟨sizes, fit, unbound⟩ := bare
  cases reused with
  | same => exact ⟨sizes, fit, unbound⟩
  | settled =>
    have still : { row with waiting := 0#usize } = row := by rw [unbound.unbound]
    exact ⟨sizes, fit, still ▸ unbound⟩
  | refit _ fit refit => exact ⟨_, fit, unbound.refit refit⟩

/-- The entry `new` where there was `old`: a closed socket may have left it, and it may be a new one. -/
inductive UdpEntryFreed : Option sockets.UdpEntry → Option sockets.UdpEntry → Prop
  | same (e) : UdpEntryFreed e e
  | left {e} (leaving : e.state = .Leaving) : UdpEntryFreed (some e) (some { e with state := .Free })
  | new : UdpEntryFreed none (some .EMPTY)

theorem UdpEntryFreed.trans {a b c} (first : UdpEntryFreed a b) (second : UdpEntryFreed b c) : UdpEntryFreed a c := by
  cases first with
  | same => exact second
  | left leaving =>
    cases second with
    | same => exact .left leaving
    | left again => cases again
  | new =>
    cases second with
    | same => exact .new
    | left again => simp [sockets.UdpEntry.EMPTY] at again

/-- UDP's own part of it: the rows. -/
structure UdpLayerReused (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : Udp UM U P Rows Addr) : Prop where
  layer : after = { before with rows := after.rows }
  some_ : ∀ i row, (udpRowsOf udp).row before.rows i = ok (some row) →
    ∃ next, (udpRowsOf udp).row after.rows i = ok (some next) ∧ UdpRowReused udp row next
  none_ : ∀ i, (udpRowsOf udp).row before.rows i = ok none → (udpRowsOf udp).row after.rows i = ok none ∨
    udp.AT_OPEN = ok true ∧ ∃ next, (udpRowsOf udp).row after.rows i = ok (some next) ∧ UdpRowBare udp next
  /-- There are no fewer rows, and each new one is there. -/
  made : ∀ n, (udpRowsOf udp).count before.rows = ok n → ∃ n', (udpRowsOf udp).count after.rows = ok n' ∧
    n.val ≤ n'.val ∧ ∀ i : Usize, n.val ≤ i.val → i.val < n'.val →
      ∃ next, (udpRowsOf udp).row after.rows i = ok (some next) ∧ UdpRowBare udp next

/-- Rows that no handle names were left or made, and may have other queues. -/
structure UdpTableReused (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : Table) : Prop
    extends UdpLayerReused udp before.udp after.udp where
  set : after.set = before.set
  entries : ∀ old, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old →
    ∃ new, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new ∧
      ∀ i : Nat, UdpEntryFreed old.val[i]? new.val[i]?
  /-- The row of a socket is not touched. -/
  named : ∀ old, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old →
    ∀ (i : Usize) e, old[i]? = some e → e.state = .Named →
      (udpRowsOf udp).row after.udp.rows i = (udpRowsOf udp).row before.udp.rows i

/-- Rows that were reused, and no new one. -/
theorem UdpRowsReused.layer {before after : Udp UM U P Rows Addr} (reused : UdpRowsReused udp before.rows after.rows)
    (fields : after = { before with rows := after.rows }) : UdpLayerReused udp before after where
  layer := fields
  some_ := reused.some_
  none_ i none_ := .inl (reused.none_ i none_)
  made n count := ⟨n, reused.count.trans count, le_rfl, fun _ past inside => absurd inside (Nat.not_lt.mpr past)⟩

/-- A row that is there now was there before, or is a new one. -/
theorem UdpLayerReused.back {before after : Udp UM U P Rows Addr} (reused : UdpLayerReused udp before after)
    (rows : RowsLawful (udpRowsOf udp)) {i : Usize} {next : Socket U P}
    (read : (udpRowsOf udp).row after.rows i = ok (some next)) :
    (∃ row, (udpRowsOf udp).row before.rows i = ok (some row) ∧ UdpRowReused udp row next) ∨
      (udpRowsOf udp).row before.rows i = ok none ∧ UdpRowBare udp next := by
  obtain ⟨_ | row, _, was, -⟩ := rows.1 before.rows i
  · rcases reused.none_ i was with none_ | ⟨_, _, now, bare⟩
    · cases Library.ok_inj (none_.symm.trans read)
    · cases Library.ok_inj (now.symm.trans read)
      exact .inr ⟨was, bare⟩
  · obtain ⟨_, now, reused⟩ := reused.some_ i row was
    cases Library.ok_inj (now.symm.trans read)
    exact .inl ⟨row, was, reused⟩

theorem UdpTableReused.trans {a b c : Table} (first : UdpTableReused udp a b) (second : UdpTableReused udp b c) :
    UdpTableReused udp a c where
  set := second.set.trans first.set
  layer := second.layer.trans (by rw [first.layer])
  entries old read := by
    obtain ⟨mid, readMid, one⟩ := first.entries old read
    obtain ⟨new, readNew, two⟩ := second.entries mid readMid
    exact ⟨new, readNew, fun i => (one i).trans (two i)⟩
  some_ i row read := by
    obtain ⟨_, mid, one⟩ := first.some_ i row read
    obtain ⟨next, now, two⟩ := second.some_ i _ mid
    exact ⟨next, now, one.trans two⟩
  none_ i none_ := by
    rcases first.none_ i none_ with none_ | ⟨gives, _, mid, bare⟩
    · exact second.none_ i none_
    · obtain ⟨next, now, reused⟩ := second.some_ i _ mid
      exact .inr ⟨gives, next, now, reused.bare bare⟩
  made n count := by
    obtain ⟨mid, counted, more, made⟩ := first.made n count
    obtain ⟨last, now, most, new⟩ := second.made mid counted
    refine ⟨last, now, more.trans most, fun i past inside => ?_⟩
    by_cases there : i.val < mid.val
    · obtain ⟨_, was, bare⟩ := made i past there
      obtain ⟨next, now, reused⟩ := second.some_ i _ was
      exact ⟨next, now, reused.bare bare⟩
    · exact new i (Nat.le_of_not_lt there) inside
  named old read i e was named := by
    obtain ⟨mid, readMid, one⟩ := first.entries old read
    have still : mid[i]? = some e := by
      have one := one i.val
      rw [show old.val[i.val]? = some e from was] at one
      change mid.val[i.val]? = _
      generalize mid.val[i.val]? = now at one
      cases one with
      | same => rfl
      | left leaving => cases named.symm.trans leaving
    exact (second.named mid readMid i e still named).trans (first.named old read i e was named)

/-- The row at `at_`, which no handle names, was reused, and no entry changed. -/
theorem UdpRowsReused.table {before : Table} {host : Udp UM U P Rows Addr} {at_ : Usize}
    {entries : Slice sockets.UdpEntry} {e : sockets.UdpEntry} (reused : UdpRowsReused udp before.udp.rows host.rows)
    (fields : host = { before.udp with rows := host.rows })
    (others : ∀ i, i ≠ at_ → (udpRowsOf udp).row host.rows i = (udpRowsOf udp).row before.udp.rows i)
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (was : entries[at_]? = some e) (unnamed : e.state ≠ .Named) :
    UdpTableReused udp before { before with udp := host } where
  __ := reused.layer fields
  set := rfl
  entries old read := ⟨old, read, fun _ => .same _⟩
  named _ again i _ found named := others i fun here => by
    subst here
    cases Library.ok_inj (read.symm.trans again)
    cases Option.some.inj (was.symm.trans found)
    exact unnamed named

theorem UdpTableReused.refl (table : Table) : UdpTableReused udp table table where
  set := rfl
  layer := rfl
  entries old read := ⟨old, read, fun _ => .same _⟩
  some_ _ row read := ⟨row, read, .same⟩
  none_ _ none_ := .inl none_
  made n count := ⟨n, count, le_rfl, fun _ past inside => absurd inside (Nat.not_lt.mpr past)⟩
  named _ _ _ _ _ _ := rfl

theorem UdpSettled.reused {before after : Table} {entries : Slice sockets.UdpEntry} {at_ : Usize}
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (settled : UdpSettled udp before entries at_ after) : UdpTableReused udp before after := by
  cases settled with
  | kept => exact .refl _
  | freed was leaving idle settled left =>
    refine { (settled.reused idle).table settled.fields (fun _ => settled.others) read was (by simp [leaving]) with
      entries := fun old again => ?_ }
    cases Library.ok_inj (read.symm.trans again)
    refine ⟨_, left, fun i => ?_⟩
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    by_cases here : at_.val = i
    · subst here
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1, show entries.val[at_.val]? = _ from was]
      exact .left leaving
    · rw [List.getElem?_set_ne here]
      exact .same _

/-- The sweep before an open, or at the end of a poll. -/
theorem UdpSwept.reused (layer : StorageSliceVec.UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (memory : StorageSliceVec.UdpMemoryLaws udp) {before after : Table}
    (swept : UdpSwept udp before after) : UdpTableReused udp before after := by
  unfold UdpSwept at swept
  split at swept
  · have walk := swept
    unfold sockets.udp.UdpSockets.sweep_leaving at walk
    obtain ⟨_, counted, -⟩ := Library.bind_ok_inv walk
    obtain ⟨_, ran, steps, -⟩ := udpSockets_sweep_leaving_spec layer entriesLaw memory counted
    cases Library.ok_inj (swept.symm.trans ran)
    clear swept ran walk
    induction steps with
    | refl => exact .refl _
    | tail _ step reused =>
      obtain ⟨at_, step⟩ := step
      obtain ⟨_, _, read, again, settled⟩ := udpSockets_free_if_settled_spec layer entriesLaw memory _ at_
      cases Library.ok_inj (step.symm.trans again)
      exact reused.trans (settled.reused read)
  · cases Library.ok_inj swept
    exact .refl _

theorem _root_.StackGlue.Poll.UdpTableGrown.reused (rows : RowsLawful (udpRowsOf udp)) {before after : Table} {more : Bool}
    (grown : UdpTableGrown udp before after more) (gives : udp.AT_OPEN = ok true) {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) : UdpTableReused udp before after := by
  have counted := table.rowCount
  obtain ⟨entries, length, held, -⟩ := table.backing
  obtain ⟨added, _, reads, fresh⟩ := grown.storage.rows
  obtain ⟨places, now, more, reads⟩ := reads capacity counted
  have bare {next} (new : next ∈ added) : UdpRowBare udp next :=
    ⟨_, .none, by simpa [memory.QueueSizes.NONE] using fresh next new⟩
  refine { layer := congrArg (·.udp) grown.fields, some_ := fun i row read => ⟨row, ?_, .same⟩, none_ := fun i none_ => ?_
           made := fun n count => ?_, set := by rw [grown.fields]
           entries := fun old read => ?_, named := fun old read i _ found _ => ?_ }
  · rw [reads]
    split
    · exact read
    · next past => cases Library.ok_inj ((rows.2.2.1 _ _ i counted (by omega)).symm.trans read)
  · rw [reads]
    split
    · exact .inl none_
    · cases new : added[i.val - capacity.val]? with
      | none => exact .inl rfl
      | some next => exact .inr ⟨gives, next, rfl, bare (List.mem_of_getElem? new)⟩
  · cases Library.ok_inj (counted.symm.trans count)
    refine ⟨places, now, by omega, fun i past inside => ?_⟩
    have new : i.val - capacity.val < added.length := by omega
    exact ⟨_, by rw [reads, ite_eq_right (by omega), List.getElem?_eq_getElem new], bare (List.getElem_mem new)⟩
  · obtain ⟨new, now, is⟩ := grown.storage.entries old read
    refine ⟨new, now, fun i => ?_⟩
    rw [is]
    rcases Nat.lt_or_ge i old.val.length with inside | past
    · rw [List.getElem?_append_left inside]
      exact .same _
    · rw [List.getElem?_append_right past, List.getElem?_eq_none_iff.mpr past, List.getElem?_replicate]
      split
      · exact .new
      · exact .same _
  · cases Library.ok_inj (length.symm.trans read)
    exact (reads i).trans (ite_eq_left (held ▸ (List.getElem?_eq_some_iff.mp found).1))

end StackEffect
