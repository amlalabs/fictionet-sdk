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


variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- The exact native unsent moves the unique emitted candidate to the owed
report state of that same acceptance ID, with the actual slot and reason. -/
theorem publicSource_unsent_named_owes_ordinal {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {u' : UdpState} {t : ExplicitUdpTracked} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    {ledger : List PublicUdpOrdinalEntry} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary) (initial : history.OnRows udp c₀ facts₀ n set)
    (idle : set.udp.udp.send_error = none) (queued : .named t ∈ history.entries) (head : t.pos = 0)
    (chosen : set.udp.udp.chosen = t.occ.slot) (run : udpUnsent (udpMemOf udp) set.udp.udp now why = ok u') :
    u'.send_error = some why ∧ u'.send_error_at = t.occ.slot ∧
      (history.next [] [.source (.named (.unsent t.occ why))]
        (publicSourceLeft (history.entries.map (·.settled)) t.occ.slot) (some (.named t.occ, why))
        (history.lookups.set t.occ.slot .none)).OnRows udp c₀ facts₀ n
          { set with udp := { set.udp with udp := u' } } ∧
      ∃ (id : Nat) (entry : PublicUdpOrdinalEntry),
        ledger[id]? = some entry ∧ entry.sourceEntry = some (.named t) ∧
        (∀ (j : Nat) (other : PublicUdpOrdinalEntry) (source : PublicSourceEntry),
          ledger[j]? = some other → other.sourceEntry = some source →
          source.slot = t.occ.slot → source.pos = 0 → id = j) ∧
        let after := history.next [] [.source (.named (.unsent t.occ why))]
          (publicSourceLeft (history.entries.map (·.settled)) t.occ.slot) (some (.named t.occ, why))
          (history.lookups.set t.occ.slot .none)
        let left := ledger.map (PublicUdpOrdinalEntry.sourceHeadLeft t.occ.slot)
        let next := left.set id { entry with queued := none, reportOwed := some (.named t.occ, why) }
        PublicUdpOrdinalAlignment next after ordinary ∧
        next[id]? = some { entry with queued := none, reportOwed := some (.named t.occ, why) } ∧
        next.length = ledger.length ∧
        ∀ j : Nat, j ≠ id → next[j]? = ledger[j]?.map (PublicUdpOrdinalEntry.sourceHeadLeft t.occ.slot) := by
  obtain ⟨error, at_, live⟩ := publicSource_unsent_named_on_rows storage initial idle queued head chosen run
  obtain ⟨_, _, _, st⟩ := initial
  obtain ⟨id, entry, atId, source, unique⟩ := aligned.queued_source_id st.body.ordered queued
  have noneOwed : history.refusal = none := by
    cases h : history.refusal with
    | none => rfl
    | some pair =>
      have report := st.body.report
      rw [h] at report
      cases idle.symm.trans report.1
  have ⟨alignedLeft, length, all⟩ := aligned.source_head_left
    (after := history.next [] [.source (.named (.unsent t.occ why))]
      (publicSourceLeft (history.entries.map (·.settled)) t.occ.slot) history.refusal
      (history.lookups.set t.occ.slot .none)) t.occ.slot rfl rfl
    (by simp [PublicSourceHistory.next]; rfl)
  have retired : (ledger.map (PublicUdpOrdinalEntry.sourceHeadLeft t.occ.slot))[id]? =
      some { entry with queued := none } := by
    simp only [all, atId, Option.map_some, PublicUdpOrdinalEntry.named_head_left source head]
  have ⟨alignedAfter, owedId, lengthAfter, otherIds⟩ := alignedLeft.set_owed
    (after := history.next [] [.source (.named (.unsent t.occ why))]
      (publicSourceLeft (history.entries.map (·.settled)) t.occ.slot) (some (.named t.occ, why))
      (history.lookups.set t.occ.slot .none)) retired noneOwed (.named t.occ) why rfl rfl rfl
  exact ⟨error, at_, live, id, entry, atId, source,
    fun j other tracked read source' i pos => unique j other tracked read source' i (pos.trans head.symm),
    alignedAfter, owedId, lengthAfter.trans length, fun j differs => (otherIds j differs).trans (all j)⟩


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

/-- The native pull reports the named acceptance that owed it. The same
returned state includes the actual following failed-lookup scan. -/
theorem publicSource_pull_reports_owed_ordinal {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {u' : UdpState}
    {ledger : List PublicUdpOrdinalEntry} {ordinary : List (Usize × Udp.Host.PendingSend)}
    {occ : ExplicitUdpOccurrence} {why : fictionet_interface_datagrams.SendRefusal} {now : U64}
    {report : layer.Pulled Ab}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (initial : history.OnRows udp c₀ facts₀ n set)
    (owed : history.refusal = some (.named occ, why))
    (run : (udpLayerTakes (udpMemOf udp)).pull set.udp.udp now = ok (report, u')) :
    report = .Up (.IpResult (some occ.slot) (.Refused why)) ∧
    Udp.queue_failed_v6 (udpMemOf udp) { set.udp.udp with send_error := none } = ok u' ∧
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry),
      ledger[id]? = some entry ∧ entry.reportOwed = some (.named occ, why) ∧
      ∀ (j : Nat) (other : PublicUdpOrdinalEntry) (owed' : PublicSourceOccurrence ×
        fictionet_interface_datagrams.SendRefusal), ledger[j]? = some other → other.reportOwed = some owed' → id = j := by
  obtain ⟨_, _, _, st⟩ := initial
  have slot := st.body.report
  rw [owed] at slot
  have notUnfit := st.notUnfit.resolve_left (by rw [slot.1]; simp)
  change (udpLayerTakes (udpMemOf udp)).pull set.udp.udp now = _ at run
  rw [pull_ip_refusal_effect (udpMemOf udp) set.udp.udp now slot.1 notUnfit] at run
  obtain ⟨_, scan, ran⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨by rw [slot.2.1]; rfl, scan, aligned.owed_id owed⟩

#print axioms PublicUdpOrdinalAlignment.set_owed
#print axioms publicSource_pull_reports_owed_ordinal
#print axioms publicSource_unsent_named_owes_ordinal

end StackGlue.Poll
