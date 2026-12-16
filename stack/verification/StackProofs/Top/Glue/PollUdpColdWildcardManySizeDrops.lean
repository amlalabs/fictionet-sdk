import StackProofs.Top.Glue.PollUdpColdWildcardManyState

/-! # Native head drops on rows with queued cold UDP wildcards

A size change or a failed IPv6 lookup takes entries off the front of a row's
native FIFO, one per call, and never from inside it. `ColdWildcardDropAt` is one
such drop read off the native rows: the entry, why it went, the report the pull
gives for it, and which tracked wildcard it was, if any. `ColdWildcardDrops` is
a list of them in native order.

- `ColdWildcardDrops.row`: each row's old queue is the entries dropped from that
  row, in order, and then its new queue, whose entries and octets are as before.
- `ColdWildcardDrops.tracked_eq`: the trackers left are the old ones not dropped,
  each moved down by the number of drops on its own row.
- `ColdWildcardDrops.occs`: which drops of a row were wildcards. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- One entry native code dropped from the front of row `slot`. `occ` is the
tracked wildcard it was, or none for an ordinary packet; `report` is what the
pull that empties the `send_error` slot answers for it. -/
structure ColdWildcardManyDrop where
  slot : Usize
  entry : Meta
  occ : Option ColdWildcardOccurrence
  report : Ab

/-- The wildcard tracked at index `k` of row `i`. -/
def coldWildcardOccAt (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat) :
    Option ColdWildcardOccurrence :=
  (tracked.find? fun t => decide (t.occ.slot = i ∧ t.pos = k)).map (·.occ)

/-- The trackers after `gone i` entries left the front of each row `i`. -/
def coldWildcardAfterDrops (gone : Usize → Nat) (tracked : List ColdWildcardTracked) :
    List ColdWildcardTracked :=
  tracked.filterMap fun t =>
    if t.pos < gone t.occ.slot then none else some { t with pos := t.pos - gone t.occ.slot }

/-- The drops of row `i`, in native order. -/
def coldWildcardDropsAt (drops : List ColdWildcardManyDrop) (i : Usize) : List ColdWildcardManyDrop :=
  drops.filter fun d => decide (d.slot = i)

/-- Why native code dropped the head of a row whose IPv6 wait is `wait`. A
tracked wildcard goes only because it does not fit. -/
inductive ColdWildcardDropCause (z4 z6 : Usize) (wait : WaitV6) (d : ColdWildcardManyDrop) : Prop where
  | unfit (notFailed : wait ≠ .Failed)
      (unfit : fits_family d.entry.remote d.entry.len z4 z6 = ok false)
      (report : d.report = .Sent (.Refused .DoesNotFit))
  | unresolved (failed : wait = .Failed) (ordinary : d.occ = none)
      (report : d.report = .IpResult (some d.slot) (.Refused .AddressUnreachable6))

section ColdWildcardManyDrops

variable {UM U P Rows Addr : Type}
private abbrev uRowsDrops (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- One native head drop at the limits `(z4, z6)`. -/
structure ColdWildcardDropAt (mem : memory.Memory UM U P Rows Addr) (z4 z6 : Usize)
    (rows : Rows) (tracked : List ColdWildcardTracked) (d : ColdWildcardManyDrop)
    (rows' : Rows) (tracked' : List ColdWildcardTracked) : Prop where
  /-- The row loses exactly its first entry; the metadata and octets stay where they were. -/
  head : ∃ sock tx' es met pay, (uRowsDrops mem).row rows d.slot = ok (some sock) ∧
    (uRowsDrops mem).row rows' d.slot = ok (some { sock with tx := tx', wait_v6 := .None }) ∧
    ColdWildcardDropCause z4 z6 sock.wait_v6 d ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (d.entry :: es) met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' es met pay ∧
    ∀ occ, d.occ = some occ → ∃ check, (check = .Unchecked ∨ check = .Held) ∧
      ColdWildcardEntryMatch occ check pay.val d.entry
  other : ∀ j, j ≠ d.slot → (uRowsDrops mem).row rows' j = (uRowsDrops mem).row rows j
  count : (uRowsDrops mem).count rows' = (uRowsDrops mem).count rows
  occ : d.occ = coldWildcardOccAt tracked d.slot 0
  trackers : tracked' = coldWildcardAfterDrops (fun j => if j = d.slot then 1 else 0) tracked

/-- Native head drops in the order they happened. -/
inductive ColdWildcardDrops (mem : memory.Memory UM U P Rows Addr) (z4 z6 : Usize) :
    Rows → List ColdWildcardTracked → List ColdWildcardManyDrop → Rows → List ColdWildcardTracked → Prop where
  | nil (rows : Rows) (tracked : List ColdWildcardTracked) :
      ColdWildcardDrops mem z4 z6 rows tracked [] rows tracked
  | cons {rows rows₁ rows' : Rows} {tracked tracked₁ tracked' : List ColdWildcardTracked}
      {d : ColdWildcardManyDrop} {drops : List ColdWildcardManyDrop}
      (first : ColdWildcardDropAt mem z4 z6 rows tracked d rows₁ tracked₁)
      (rest : ColdWildcardDrops mem z4 z6 rows₁ tracked₁ drops rows' tracked') :
      ColdWildcardDrops mem z4 z6 rows tracked (d :: drops) rows' tracked'

theorem ColdWildcardDrops.append {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows₁ rows' : Rows} {tracked tracked₁ tracked' : List ColdWildcardTracked}
    {drops later : List ColdWildcardManyDrop}
    (first : ColdWildcardDrops mem z4 z6 rows tracked drops rows₁ tracked₁)
    (rest : ColdWildcardDrops mem z4 z6 rows₁ tracked₁ later rows' tracked') :
    ColdWildcardDrops mem z4 z6 rows tracked (drops ++ later) rows' tracked' := by
  induction first with
  | nil => exact rest
  | cons one _ ih => exact .cons one (ih rest)

/-! ## Trackers -/

theorem coldWildcardAfterDrops_zero (tracked : List ColdWildcardTracked) :
    coldWildcardAfterDrops (fun _ => 0) tracked = tracked := by
  simp [coldWildcardAfterDrops]

theorem coldWildcardAfterDrops_add (gone later : Usize → Nat) (tracked : List ColdWildcardTracked) :
    coldWildcardAfterDrops later (coldWildcardAfterDrops gone tracked) =
      coldWildcardAfterDrops (fun i => gone i + later i) tracked := by
  unfold coldWildcardAfterDrops
  rw [List.filterMap_filterMap]
  refine List.filterMap_congr fun t _ => ?_
  by_cases h : t.pos < gone t.occ.slot
  · simp [h, Nat.lt_add_right (later t.occ.slot) h]
  · simp only [h, ↓reduceIte, Option.bind_some, Nat.sub_sub]
    congr 1
    exact propext (by omega)

/-- A tracker left is an old one, moved down by the entries gone from its row. -/
theorem mem_coldWildcardAfterDrops {gone : Usize → Nat} {tracked : List ColdWildcardTracked}
    {t : ColdWildcardTracked} :
    t ∈ coldWildcardAfterDrops gone tracked ↔
      { t with pos := t.pos + gone t.occ.slot } ∈ tracked := by
  unfold coldWildcardAfterDrops
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨old, hMem, hEq⟩
    split at hEq
    · cases hEq
    · rename_i hLe
      obtain rfl := Option.some.inj hEq
      simpa [Nat.sub_add_cancel (Nat.le_of_not_lt hLe)] using hMem
  · intro hMem
    exact ⟨_, hMem, by simp⟩

theorem coldWildcardOccAt_afterDrops (gone : Usize → Nat) (tracked : List ColdWildcardTracked)
    (i : Usize) (k : Nat) :
    coldWildcardOccAt (coldWildcardAfterDrops gone tracked) i k =
      coldWildcardOccAt tracked i (gone i + k) := by
  unfold coldWildcardOccAt coldWildcardAfterDrops
  induction tracked with
  | nil => rfl
  | cons t rest ih =>
    rw [List.filterMap_cons, List.find?_cons]
    by_cases hSlot : t.occ.slot = i
    · by_cases hPos : t.pos = gone i + k
      · simp [hSlot, hPos]
      · by_cases hGone : t.pos < gone i
        · simpa [hSlot, hPos, hGone] using ih
        · have : t.pos - gone i ≠ k := by omega
          simpa [hSlot, hPos, hGone, List.find?_cons, this] using ih
    · by_cases hGone : t.pos < gone t.occ.slot
      · simpa [hSlot, hGone] using ih
      · simpa [hSlot, hGone, List.find?_cons] using ih

theorem coldWildcardDropsAt_cons (d : ColdWildcardManyDrop) (drops : List ColdWildcardManyDrop)
    (i : Usize) : coldWildcardDropsAt (d :: drops) i =
      if d.slot = i then d :: coldWildcardDropsAt drops i else coldWildcardDropsAt drops i := by
  unfold coldWildcardDropsAt
  rw [List.filter_cons]; simp

/-- The trackers left, from the number of drops on each row alone. -/
theorem ColdWildcardDrops.tracked_eq {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked') :
    tracked' = coldWildcardAfterDrops (fun i => (coldWildcardDropsAt drops i).length) tracked := by
  induction gone with
  | nil => exact (coldWildcardAfterDrops_zero _).symm
  | @cons _ _ _ _ _ _ d _ first _ ih =>
    rw [ih, first.trackers, coldWildcardAfterDrops_add]
    congr 1; funext i
    rw [coldWildcardDropsAt_cons]
    by_cases h : i = d.slot
    · subst h; simp [Nat.add_comm]
    · simp [h, Ne.symm h]

/-- The `k`-th drop of row `i` was the wildcard tracked at index `k` of that row
before any of them, or an ordinary packet when there was none. -/
theorem ColdWildcardDrops.occs {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked') (i : Usize) :
    (coldWildcardDropsAt drops i).map (·.occ) =
      (List.range (coldWildcardDropsAt drops i).length).map (coldWildcardOccAt tracked i) := by
  induction gone with
  | nil => rfl
  | cons first _ ih =>
    rw [first.trackers, funext (coldWildcardOccAt_afterDrops _ _ i)] at ih
    rw [coldWildcardDropsAt_cons]
    split
    · rename_i h
      subst h
      rw [List.map_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, first.occ,
        List.map_map]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      simp [Nat.add_comm 1 k]
    · rename_i h
      simpa [Ne.symm h] using ih

/-! ## Rows -/

/-- A queue has one view. -/
theorem coldWildcard_view_unique {M Q : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef Q (Slice U8)} {q : Queue M Q} {es es' : List Meta}
    {met met' : Slice Meta} {pay pay' : Slice U8}
    (v : View refM refP q es met pay) (v' : View refM refP q es' met' pay') :
    es' = es ∧ met' = met ∧ pay' = pay := by
  obtain rfl := Library.ok_inj (v'.hmeta.symm.trans v.hmeta)
  obtain rfl := Library.ok_inj (v'.hpay.symm.trans v.hpay)
  have hLen : es'.length = es.length := v'.len.symm.trans v.len
  exact ⟨List.ext_getElem hLen fun k h₁ h₂ =>
    Option.some.inj ((v'.slots k h₁).symm.trans (v.slots k h₂)), rfl, rfl⟩

/-- Row by row: the old queue is the entries dropped from this row, in order,
and then the new queue, read from the same metadata and octets. A row nothing
was dropped from is the same socket; any other keeps all but its transmit queue
and IPv6 wait. -/
theorem ColdWildcardDrops.row {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked')
    {i : Usize} {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (hRow : (uRowsDrops mem).row rows i = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay) :
    ∃ sock' es', (uRowsDrops mem).row rows' i = ok (some sock') ∧
      es = (coldWildcardDropsAt drops i).map (·.entry) ++ es' ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock'.tx es' met pay ∧
      sock' = { sock with tx := sock'.tx, wait_v6 := sock'.wait_v6 } ∧
      (coldWildcardDropsAt drops i = [] → sock' = sock) := by
  induction gone generalizing sock es with
  | nil => exact ⟨sock, es, hRow, rfl, view, rfl, fun _ => rfl⟩
  | cons first _ ih =>
    rw [coldWildcardDropsAt_cons]
    split
    · rename_i h
      subst h
      obtain ⟨old, tx', rest, met₁, pay₁, hOld, hNew, _, vOld, vNew, _⟩ := first.head
      obtain rfl := Option.some.inj (Library.ok_inj (hOld.symm.trans hRow))
      obtain ⟨rfl, rfl, rfl⟩ := coldWildcard_view_unique vOld view
      obtain ⟨sock', es', hR, rfl, hView, hSock, _⟩ := ih hNew vNew
      exact ⟨sock', es', hR, rfl, hView, by rw [hSock], by simp⟩
    · rename_i h
      exact ih ((first.other i (Ne.symm h)).trans hRow) view

/-- An empty row stays empty, and so does the number of rows. -/
theorem ColdWildcardDrops.table {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked') :
    (uRowsDrops mem).count rows' = (uRowsDrops mem).count rows ∧
    ∀ i, coldWildcardDropsAt drops i = [] →
      (uRowsDrops mem).row rows' i = (uRowsDrops mem).row rows i := by
  induction gone with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons first _ ih =>
    refine ⟨ih.1.trans first.count, fun i hi => ?_⟩
    rw [coldWildcardDropsAt_cons] at hi
    split at hi
    · cases hi
    · rename_i h
      exact (ih.2 i hi).trans (first.other i (Ne.symm h))

end ColdWildcardManyDrops

#print axioms ColdWildcardDrops.tracked_eq
#print axioms ColdWildcardDrops.occs
#print axioms ColdWildcardDrops.row
#print axioms ColdWildcardDrops.table

end StackGlue.Poll
