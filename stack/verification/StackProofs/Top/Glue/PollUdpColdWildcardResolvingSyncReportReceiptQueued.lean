import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncDrops

/-! # The tracked wildcards as entries of the native rows

This is all the two drains of a sync need to know of the wildcards: which entry
of its row each one is. It names no model state and no phase. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardRowsQueued

variable {UM U P Rows Addr : Type}
private abbrev uRowsRq (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Every row's queue reads back, and the wildcard tracked at an index of a row
is the entry there. -/
def ColdWildcardRowsQueued (mem : memory.Memory UM U P Rows Addr) (rows : Rows)
    (tracked : List ColdWildcardTracked) : Prop :=
  ∀ i sock, (uRowsRq mem).row rows i = ok (some sock) → ∃ es met pay,
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay ∧
    ∀ k occ, coldWildcardOccAt tracked i k = some occ → ∃ m check, es[k]? = some m ∧
      (check = .Unchecked ∨ check = .Held) ∧ ColdWildcardEntryMatch occ check pay.val m

/-- A row whose first entry is a tracked wildcard waits for the lookup named for it. -/
def ColdWildcardRowsWait (mem : memory.Memory UM U P Rows Addr) (rows : Rows)
    (tracked : List ColdWildcardTracked) (lookups : ColdWildcardLookups) : Prop :=
  ∀ i sock, (uRowsRq mem).row rows i = ok (some sock) → coldWildcardOccAt tracked i 0 ≠ none →
    sock.wait_v6 = (lookups i).native

/-- The first entry of row `i` leaves. The other entries move down by one. -/
theorem ColdWildcardRowsQueued.head_left {mem : memory.Memory UM U P Rows Addr} {rows rows' : Rows}
    {tracked : List ColdWildcardTracked} (queued : ColdWildcardRowsQueued mem rows tracked) {i : Usize}
    {sock sock' : Socket U P} {m : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (read : (uRowsRq mem).row rows i = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: es) met pay)
    (read' : (uRowsRq mem).row rows' i = ok (some sock'))
    (view' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock'.tx es met pay)
    (other : ∀ j, j ≠ i → (uRowsRq mem).row rows' j = (uRowsRq mem).row rows j) :
    ColdWildcardRowsQueued mem rows' (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) := by
  intro j sk here
  by_cases eq : j = i
  · subst eq
    obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans here))
    obtain ⟨es₀, met₀, pay₀, view₀, owns⟩ := queued j sock read
    obtain ⟨rfl, rfl, rfl⟩ := coldWildcard_view_unique view view₀
    refine ⟨es, _, _, view', fun k occ at_ => ?_⟩
    rw [coldWildcardOccAt_afterDrops] at at_
    obtain ⟨m', check, entry, rest⟩ := owns _ occ at_
    exact ⟨m', check, by simpa [coldWildcardOneGone, Nat.add_comm 1 k] using entry, rest⟩
  · obtain ⟨es₀, met₀, pay₀, view₀, owns⟩ := queued j sk ((other j eq).symm.trans here)
    refine ⟨es₀, met₀, pay₀, view₀, fun k occ at_ => owns k occ ?_⟩
    rw [coldWildcardOccAt_afterDrops] at at_
    simpa [coldWildcardOneGone, eq] using at_

/-- A row the native table holds an entry on is read as its first entry and the rest. -/
theorem ColdWildcardRowsQueued.head {mem : memory.Memory UM U P Rows Addr} {rows : Rows}
    {tracked : List ColdWildcardTracked} (queued : ColdWildcardRowsQueued mem rows tracked) {i : Usize}
    {sock : Socket U P} (read : (uRowsRq mem).row rows i = ok (some sock)) (nonempty : sock.tx.len ≠ 0#usize) :
    ∃ m es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: es) met pay ∧
      ∀ occ, coldWildcardOccAt tracked i 0 = some occ → ∃ check, (check = .Unchecked ∨ check = .Held) ∧
        ColdWildcardEntryMatch occ check pay.val m := by
  obtain ⟨es, met, pay, view, owns⟩ := queued i sock read
  cases es with
  | nil => exact (nonempty (UScalar.eq_of_val_eq view.len)).elim
  | cons m es =>
    refine ⟨m, es, met, pay, view, fun occ at_ => ?_⟩
    obtain ⟨m', check, entry, rest⟩ := owns 0 occ at_
    obtain rfl := Option.some.inj entry
    exact ⟨check, rest⟩

theorem ColdWildcardFailedDropAt.queued {mem : memory.Memory UM U P Rows Addr} {rows rows' : Rows}
    {tracked tracked' : List ColdWildcardTracked} {lookups lookups' : ColdWildcardLookups} {d : ColdWildcardManyDrop}
    (one : ColdWildcardFailedDropAt mem rows tracked lookups d rows' tracked' lookups')
    (queued : ColdWildcardRowsQueued mem rows tracked) : ColdWildcardRowsQueued mem rows' tracked' := by
  obtain ⟨sock, tx', es, met, pay, read, read', _, view, view', _⟩ := one.head
  rw [one.trackers]
  exact queued.head_left read view read' view' one.other

theorem ColdWildcardFailedDropAt.waits {mem : memory.Memory UM U P Rows Addr} {rows rows' : Rows}
    {tracked tracked' : List ColdWildcardTracked} {lookups lookups' : ColdWildcardLookups} {d : ColdWildcardManyDrop}
    (one : ColdWildcardFailedDropAt mem rows tracked lookups d rows' tracked' lookups')
    (waits : ColdWildcardRowsWait mem rows tracked lookups) : ColdWildcardRowsWait mem rows' tracked' lookups' := by
  intro j sk here wild
  rw [one.lookupsLeft]
  by_cases eq : j = d.slot
  · subst eq
    obtain ⟨_, _, _, _, _, _, read', _⟩ := one.head
    obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans here))
    rw [ColdWildcardLookups.set_same]; rfl
  · rw [ColdWildcardLookups.set_other _ eq]
    refine waits j sk ((one.other j eq).symm.trans here) ?_
    rw [one.trackers, coldWildcardOccAt_afterDrops] at wild
    simpa [coldWildcardOneGone, eq] using wild

theorem ColdWildcardFailedDrops.queued {mem : memory.Memory UM U P Rows Addr} {rows rows' : Rows}
    {tracked tracked' : List ColdWildcardTracked} {lookups lookups' : ColdWildcardLookups}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups')
    (queued : ColdWildcardRowsQueued mem rows tracked) : ColdWildcardRowsQueued mem rows' tracked' := by
  induction gone with
  | nil => exact queued
  | cons one _ ih => exact ih (one.queued queued)

theorem ColdWildcardDropAt.queued {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize} {rows rows' : Rows}
    {tracked tracked' : List ColdWildcardTracked} {d : ColdWildcardManyDrop}
    (one : ColdWildcardDropAt mem z4 z6 rows tracked d rows' tracked')
    (queued : ColdWildcardRowsQueued mem rows tracked) : ColdWildcardRowsQueued mem rows' tracked' := by
  obtain ⟨sock, tx', es, met, pay, read, read', _, view, view', _⟩ := one.head
  rw [one.trackers]
  exact queued.head_left read view read' view' one.other

/-- What the resolving state says of the rows. -/
theorem ColdWildcardManyResolvingBody.rows_queued {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsRq mem)) {c : Cfg} {s : Udp UM U P Rows Addr} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal) :
    ColdWildcardRowsQueued mem s.rows tracked ∧ ColdWildcardRowsWait mem s.rows tracked lookups := by
  have queued : ColdWildcardRowsQueued mem s.rows tracked := fun i sock read => by
    have inside : i.val < n.val := by
      by_contra out
      rw [laws.past s.rows n i b.count (Nat.le_of_not_lt out)] at read
      cases Library.ok_inj read
    obtain ⟨es, met, pay, queue⟩ := (b.fifo i sock inside read).tx
    refine ⟨es, met, pay, queue.view, fun k occ at_ => ?_⟩
    obtain ⟨t, find, rfl⟩ := Option.map_eq_some_iff.mp at_
    have here := List.find?_some find
    simp only [decide_eq_true_eq] at here
    obtain ⟨m, check, entry, phase, match_⟩ := queue.wildcards t (List.mem_of_find?_eq_some find) here.1
    rw [here.2] at entry
    refine ⟨m, check, entry, ?_, match_⟩
    cases p : t.phase <;> rw [p] at phase <;> cases phase <;> simp
  refine ⟨queued, fun i sock read wild => ?_⟩
  have inside : i.val < n.val := by
    by_contra out
    rw [laws.past s.rows n i b.count (Nat.le_of_not_lt out)] at read
    cases Library.ok_inj read
  obtain ⟨occ, at_⟩ := Option.ne_none_iff_exists'.mp wild
  have nonempty : sock.tx.len ≠ 0#usize := fun empty => by
    obtain ⟨es, _, _, view, owns⟩ := queued i sock read
    obtain ⟨_, _, entry, _⟩ := owns 0 occ at_
    have len := view.len
    rw [empty] at len
    rw [List.length_eq_zero_iff.mp len.symm] at entry
    cases entry
  have head := b.heads i sock inside read nonempty
  rwa [ite_eq_left (by rw [coldWildcardAt_eq_isSome, at_]; rfl)] at head

end ColdWildcardRowsQueued

#print axioms ColdWildcardRowsQueued.head_left
#print axioms ColdWildcardManyResolvingBody.rows_queued

end StackGlue.Poll
