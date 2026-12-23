import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapOrdinals
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapRefusal

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect UdpLayerSim UdpLayerRfc Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

def BootstrapUdpOrdinal.afterHead (slot : Usize) (at_ : BootstrapUdpOrdinal) : Option BootstrapUdpOrdinal :=
  if at_.1.slot = slot then if at_.2 = 0 then none else some (at_.1, at_.2 - 1) else some at_

theorem BootstrapUdpOrdinalAligned.popped
    {positions : List (Option BootstrapUdpOrdinal)} {entries : List BootstrapUdpTracked}
    (aligned : BootstrapUdpOrdinalAligned positions entries) (slot : Usize) :
    BootstrapUdpOrdinalAligned (positions.map (·.bind (BootstrapUdpOrdinal.afterHead slot)))
      (bootstrapUdpPopped slot entries) := by
  unfold BootstrapUdpOrdinalAligned at *
  simp only [List.filterMap_map, Function.id_comp]
  rw [← List.filterMap_filterMap]
  change (positions.filterMap _root_.id).filterMap (BootstrapUdpOrdinal.afterHead slot) = _
  rw [aligned, List.filterMap_map, bootstrapUdpPopped, List.map_filterMap]
  apply List.filterMap_congr
  intro t _
  by_cases matched : t.occ.slot = slot <;> by_cases zero : t.pos = 0 <;>
    simp [BootstrapUdpOrdinal.afterHead, matched, zero]

theorem BootstrapUdpOrdinalAligned.queued_id
    {positions : List (Option BootstrapUdpOrdinal)} {entries : List BootstrapUdpTracked}
    (aligned : BootstrapUdpOrdinalAligned positions entries)
    (ordered : entries.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    {t : BootstrapUdpTracked} (queued : t ∈ entries) :
    ∃ id : Nat, positions[id]? = some (some (t.occ, t.pos)) ∧
      ∀ (j : Nat) (occ : BootstrapUdpOccurrence) (pos : Nat),
        positions[j]? = some (some (occ, pos)) → occ.slot = t.occ.slot → pos = t.pos → id = j := by
  unfold BootstrapUdpOrdinalAligned at aligned
  have member : (t.occ, t.pos) ∈ positions.filterMap id := by
    rw [aligned]
    exact List.mem_map_of_mem queued
  obtain ⟨entry, member, exactEntry⟩ := List.mem_filterMap.mp member
  obtain rfl : entry = some (t.occ, t.pos) := exactEntry
  obtain ⟨id, read⟩ := List.mem_iff_getElem?.mp member
  refine ⟨id, read, ?_⟩
  have positional : (positions.filterMap _root_.id).Pairwise (fun a b => a.1.slot = b.1.slot → a.2 < b.2) := by
    rw [aligned, List.pairwise_map]
    exact ordered
  rw [List.pairwise_filterMap] at positional
  obtain ⟨hi, eqA⟩ := List.getElem?_eq_some_iff.mp read
  intro j occ pos read' sameSlot samePos
  obtain ⟨hj, eqB⟩ := List.getElem?_eq_some_iff.mp read'
  rcases lt_trichotomy id j with earlier | sameId | later
  · have test := List.pairwise_iff_getElem.mp positional id j hi hj earlier
    rw [eqA, eqB] at test
    exact (Nat.lt_irrefl _ (samePos ▸ test _ rfl _ rfl sameSlot.symm)).elim
  · exact sameId
  · have test := List.pairwise_iff_getElem.mp positional j id hj hi later
    rw [eqB, eqA] at test
    exact (Nat.lt_irrefl _ (samePos ▸ test _ rfl _ rfl sameSlot)).elim

/-- A literal native refusal of a bootstrap FIFO head retires just its
projected acceptance index and records the real fit test and native answer. -/
theorem bootstrapUdp_refused_retires_ordinal {UM U P Rows Addr : Type}
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {n : Usize}
    {before after : Udp UM U P Rows Addr} {entries : List BootstrapUdpTracked}
    {positions : List (Option BootstrapUdpOrdinal)} {t : BootstrapUdpTracked}
    (table : BootstrapUdpTable mem n before entries) (aligned : BootstrapUdpOrdinalAligned positions entries)
    (here : t ∈ entries) (head : t.pos = 0) {now : U64}
    {report : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)}
    {a : AddressLists} (reads : ReadsAs mem.AddressListInst before.addresses a)
    (run : Udp.unsendable mem before t.occ.slot now = ok (report, after)) :
    ∃ (fits : Bool) (row : Socket U P) (es : List Meta) (met : Slice Meta) (pay : Slice U8) (m : Meta) (id : Nat),
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before.rows t.occ.slot = ok (some row) ∧
      UdpTxView mem row.tx es met pay ∧ es[0]? = some m ∧ BootstrapUdpEntry t.occ t.check pay.val m ∧
      fits_family m.remote m.len before.size4_max before.size6_max = ok fits ∧
      report = .Up (.Unsent t.occ.slot (if fits then .SourceNotLocal else .DoesNotFit) (.V4 t.occ.remote)) ∧
      after = { before with rows := after.rows } ∧ BootstrapUdpTable mem n after (bootstrapUdpPopped t.occ.slot entries) ∧
      positions[id]? = some (some (t.occ, 0)) ∧
      (∀ (j : Nat) (occ : BootstrapUdpOccurrence), positions[j]? = some (some (occ, 0)) → occ.slot = t.occ.slot → id = j) ∧
      let next := positions.map (·.bind (BootstrapUdpOrdinal.afterHead t.occ.slot))
      BootstrapUdpOrdinalAligned next (bootstrapUdpPopped t.occ.slot entries) ∧
      next[id]? = some none ∧ next.length = positions.length ∧
      ∀ j : Nat, next[j]? = positions[j]?.map (·.bind (BootstrapUdpOrdinal.afterHead t.occ.slot)) := by
  obtain ⟨row, read⟩ := table.present t here
  obtain ⟨es, met, pay, view⟩ := table.views _ row read
  obtain ⟨m, at_, entry⟩ := table.tracked t here row es met pay read view
  rw [head] at at_
  obtain ⟨fits, actual, _⟩ := fits_family_ok m.remote m.len before.size4_max before.size6_max
  have size : ∀ other es' met' pay' m, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before.rows t.occ.slot =
      ok (some other) → UdpTxView mem other.tx es' met' pay' → es'[0]? = some m →
      fits_family m.remote m.len before.size4_max before.size6_max = ok fits := by
    intro other es' met' pay' m sameRow sameView atHead
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans sameRow))
    obtain ⟨rfl, _, _⟩ := view_det view sameView
    obtain rfl := Option.some.inj (at_.symm.trans atHead)
    exact actual
  obtain ⟨reported, frame, nextTable⟩ := bootstrapUdp_refused storage table here head size reads run
  obtain ⟨id, identified, unique⟩ := aligned.queued_id table.ordered here
  rw [head] at identified
  refine ⟨fits, row, es, met, pay, m, id, read, view, at_, entry, actual, reported, frame, nextTable, identified,
    fun j occ atJ sameSlot => unique j occ 0 atJ sameSlot head.symm, aligned.popped _, ?_, List.length_map _, fun _ => List.getElem?_map⟩
  simp [List.getElem?_map, identified, BootstrapUdpOrdinal.afterHead]

#print axioms BootstrapUdpOrdinalAligned.queued_id
#print axioms bootstrapUdp_refused_retires_ordinal

end StackGlue.Poll
