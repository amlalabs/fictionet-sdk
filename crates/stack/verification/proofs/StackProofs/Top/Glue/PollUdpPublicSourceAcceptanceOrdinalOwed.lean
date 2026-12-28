import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalHead

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private theorem map_set_of_same {A B : Type} {l : List A} {i : Nat} {old new : A}
    (f : A → B) (read : l[i]? = some old) (sameValue : f new = f old) :
    (l.set i new).map f = l.map f := by
  obtain ⟨inside, oldAt⟩ := List.getElem?_eq_some_iff.mp read
  rw [List.map_set, sameValue]
  have at_ : (l.map f)[i]'(by simpa using inside) = f old := by
    simp only [List.getElem_map, oldAt]
  rw [← at_, List.set_getElem_self]

private theorem filterMap_set_of_empty {A B : Type} {l : List A} {i : Nat} {old new : A}
    (f : A → Option B) (read : l[i]? = some old) (empty : l.filterMap f = []) :
    (l.set i new).filterMap f = (f new).toList := by
  induction l generalizing i with
  | nil => cases read
  | cons first rest ih =>
    have firstNone := List.forall_none_of_filterMap_eq_nil empty first List.mem_cons_self
    have restNone : rest.filterMap f = [] := by
      simpa only [List.filterMap_cons, firstNone] using empty
    cases i with
    | zero => cases h : f new <;> simp [h, restNone]
    | succ i => simpa [firstNone] using ih (i := i) read restNone

theorem PublicUdpOrdinalAlignment.set_owed {ledger : List PublicUdpOrdinalEntry}
    {history after : PublicSourceHistory} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    {i : Nat} {entry : PublicUdpOrdinalEntry} (atId : ledger[i]? = some entry)
    (idle : history.refusal = none)
    (occ : PublicSourceOccurrence) (why : fictionet_interface_datagrams.SendRefusal)
    (sources : after.entries = history.entries) (owed : after.refusal = some (occ, why))
    (sends : after.log.sends = history.log.sends) :
    let next := ledger.set i { entry with reportOwed := some (occ, why) }
    PublicUdpOrdinalAlignment next after ordinary ∧
    next[i]? = some { entry with reportOwed := some (occ, why) } ∧
    next.length = ledger.length ∧
    ∀ j : Nat, j ≠ i → next[j]? = ledger[j]? := by
  have inside := (List.getElem?_eq_some_iff.mp atId).1
  have noOwed : ledger.filterMap PublicUdpOrdinalEntry.reportOwed = [] := by simpa [idle] using aligned.owed
  refine ⟨⟨?_, ?_, ?_, ?_⟩, List.getElem?_set_self inside, List.length_set, fun _ differs =>
    List.getElem?_set_ne differs.symm⟩
  · have sameMap := map_set_of_same (new := { entry with reportOwed := some (occ, why) })
      PublicUdpOrdinalEntry.sourceEntry atId rfl
    have sameFilter := congrArg (List.filterMap id) sameMap
    rw [sources, ← aligned.sources]
    simpa only [List.filterMap_map, Function.id_comp] using sameFilter
  · have sameMap := map_set_of_same (new := { entry with reportOwed := some (occ, why) })
      PublicUdpOrdinalEntry.ordinaryEntry atId rfl
    have sameFilter := congrArg (List.filterMap id) sameMap
    rw [← aligned.ordinary]
    simpa only [List.filterMap_map, Function.id_comp] using sameFilter
  · rw [filterMap_set_of_empty _ atId noOwed, owed]
  · rw [map_set_of_same (new := { entry with reportOwed := some (occ, why) })
      PublicUdpOrdinalEntry.accepted atId rfl, aligned.sends, sends]

variable {B : Type}

theorem PublicUdpOrdinalAlignment.owed_id {ledger : List PublicUdpOrdinalEntry}
    {history : PublicSourceHistory} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    {occ : PublicSourceOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    (owed : history.refusal = some (occ, why)) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry),
      ledger[id]? = some entry ∧ entry.reportOwed = some (occ, why) ∧
      ∀ (j : Nat) (other : PublicUdpOrdinalEntry) (owed' : PublicSourceOccurrence ×
        fictionet_interface_datagrams.SendRefusal), ledger[j]? = some other → other.reportOwed = some owed' → id = j := by
  have reports : ledger.filterMap PublicUdpOrdinalEntry.reportOwed = [(occ, why)] := by simpa [owed] using aligned.owed
  have present : (occ, why) ∈ ledger.filterMap PublicUdpOrdinalEntry.reportOwed := by rw [reports]; exact List.mem_cons_self
  obtain ⟨entry, member, owner⟩ := List.mem_filterMap.mp present
  obtain ⟨id, read⟩ := List.mem_iff_getElem?.mp member
  refine ⟨id, entry, read, owner, ?_⟩
  have single : (ledger.filterMap PublicUdpOrdinalEntry.reportOwed).Pairwise (fun _ _ => False) := by rw [reports]; simp
  rw [List.pairwise_filterMap] at single
  obtain ⟨inside, was⟩ := List.getElem?_eq_some_iff.mp read
  intro j other owed' read' owner'
  obtain ⟨inside', was'⟩ := List.getElem?_eq_some_iff.mp read'
  rcases lt_trichotomy id j with earlier | sameId | later
  · have clash := List.pairwise_iff_getElem.mp single id j inside inside' earlier
    rw [was, was'] at clash
    exact (clash _ owner _ owner').elim
  · exact sameId
  · have clash := List.pairwise_iff_getElem.mp single j id inside' inside later
    rw [was', was] at clash
    exact (clash _ owner' _ owner).elim

#print axioms PublicUdpOrdinalAlignment.set_owed
end StackGlue.Poll
