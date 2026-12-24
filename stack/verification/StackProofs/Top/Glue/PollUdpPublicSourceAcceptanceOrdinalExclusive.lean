import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalPull

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- An acceptance holding the native source report slot has already left its
transmit queue. This invariant is over reached ledger transitions. -/
def PublicUdpOrdinalExclusive (ledger : List PublicUdpOrdinalEntry) : Prop :=
  ∀ entry ∈ ledger, entry.reportOwed ≠ none → entry.queued = none

theorem PublicUdpOrdinalExclusive.empty : PublicUdpOrdinalExclusive [] :=
  fun _ member => nomatch member

theorem PublicUdpOrdinalExclusive.birth {ledger : List PublicUdpOrdinalEntry}
    (state : PublicUdpOrdinalExclusive ledger) (sent : PublicUdpSend)
    (pos : Nat) (queue : PublicUdpOrdinalPosition) :
    PublicUdpOrdinalExclusive (ledger ++ [publicUdpOrdinalBirth sent pos queue]) := by
  intro entry member owed
  rcases List.mem_append.mp member with before | justBorn
  · exact state entry before owed
  · obtain rfl := List.mem_singleton.mp justBorn
    exact (owed rfl).elim

theorem PublicUdpOrdinalExclusive.map {ledger : List PublicUdpOrdinalEntry}
    (state : PublicUdpOrdinalExclusive ledger) (alter : PublicUdpOrdinalEntry → PublicUdpOrdinalEntry)
    (sameReport : ∀ entry, (alter entry).reportOwed = entry.reportOwed)
    (noQueue : ∀ entry, entry.queued = none → (alter entry).queued = none) :
    PublicUdpOrdinalExclusive (ledger.map alter) := by
  intro entry member owed
  obtain ⟨prior, was, rfl⟩ := List.mem_map.mp member
  exact noQueue prior (state prior was (sameReport prior ▸ owed))

theorem PublicUdpOrdinalExclusive.source_phase {ledger : List PublicUdpOrdinalEntry}
    (state : PublicUdpOrdinalExclusive ledger) (f : PublicSourceEntry → PublicSourceEntry) :
    PublicUdpOrdinalExclusive (ledger.map (PublicUdpOrdinalEntry.mapSource f)) :=
  state.map _ (fun _ => rfl) fun entry noQueue => by simp [PublicUdpOrdinalEntry.mapSource, noQueue]

theorem PublicUdpOrdinalExclusive.source_head_left {ledger : List PublicUdpOrdinalEntry}
    (state : PublicUdpOrdinalExclusive ledger) (slot : Usize) :
    PublicUdpOrdinalExclusive (ledger.map (PublicUdpOrdinalEntry.sourceHeadLeft slot)) :=
  state.map _ (fun _ => rfl) fun entry noQueue => by simp [PublicUdpOrdinalEntry.sourceHeadLeft, noQueue]

theorem PublicUdpOrdinalExclusive.retired_write {ledger : List PublicUdpOrdinalEntry}
    (state : PublicUdpOrdinalExclusive ledger) {id : Nat}
    {written : PublicUdpOrdinalEntry} (retired : written.queued = none) :
    PublicUdpOrdinalExclusive (ledger.set id written) := by
  intro out member report
  rcases List.mem_or_eq_of_mem_set member with prior | rfl
  · exact state out prior report
  · exact retired

theorem PublicUdpOrdinalExclusive.after_pulls (ledger : List PublicUdpOrdinalEntry) (gone : Usize → Nat) :
    PublicUdpOrdinalExclusive (ledger.map (PublicUdpOrdinalEntry.afterPulls gone)) := by
  intro entry member owed
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  exact (owed rfl).elim

theorem PublicUdpOrdinalExclusive.owed_not_queued {ledger : List PublicUdpOrdinalEntry}
    (state : PublicUdpOrdinalExclusive ledger) {id : Nat} {entry : PublicUdpOrdinalEntry}
    (read : ledger[id]? = some entry) {occ : PublicSourceOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    (owed : entry.reportOwed = some (occ, why)) :
    entry.sourceEntry = none := by
  have uniqueState := state entry (List.mem_iff_getElem?.mpr ⟨id, read⟩) (by rw [owed]; simp)
  simp [PublicUdpOrdinalEntry.sourceEntry, uniqueState]

/-- The acceptance whose report was already owed cannot also be the live
acceptance of a queued source datagram. -/
theorem PublicUdpOrdinalExclusive.owed_ne_queued {ledger : List PublicUdpOrdinalEntry}
    (state : PublicUdpOrdinalExclusive ledger) {owedId queuedId : Nat}
    {owedEntry queuedEntry : PublicUdpOrdinalEntry} {e : PublicSourceEntry}
    {occ : PublicSourceOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    (readOwed : ledger[owedId]? = some owedEntry) (owed : owedEntry.reportOwed = some (occ, why))
    (readQueued : ledger[queuedId]? = some queuedEntry) (queued : queuedEntry.sourceEntry = some e) :
    owedId ≠ queuedId := by
  intro sameId
  subst queuedId
  obtain rfl := Option.some.inj (readOwed.symm.trans readQueued)
  rw [state.owed_not_queued readOwed owed] at queued
  cases queued


variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
variable {n : Usize} {history final : PublicSourceHistory} {u out : Udp UM U P Rows Addr}
variable {answers : List (layer.Pulled Ab)} {lefts : List PublicSourcePullLeft}

/-- The report owed when the pulls begin and a tracked datagram that left in them belong to
different acceptances. -/
theorem PublicSourcePullTotals.owed_report_ne_source_left
    (totals : PublicSourcePullTotals mem history u answers lefts final out) (initial : history.OnState mem c₀ facts₀ n u)
    {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged) (exclusive : PublicUdpOrdinalExclusive ledger)
    {occ : PublicSourceOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    (owed : history.refusal = some (occ, why))
    {slot : Usize} {k : Nat} {d : PublicSourcePullLeft} {leftOcc : PublicSourceOccurrence}
    (at_ : (publicSourceLeftAt lefts slot)[k]? = some d) (source : d.occ = some leftOcc) :
    ∃ (owedId leftId : Nat) (owedEntry leftEntry : PublicUdpOrdinalEntry) (e : PublicSourceEntry),
      ledger[owedId]? = some owedEntry ∧ owedEntry.reportOwed = some (occ, why) ∧
      ledger[leftId]? = some leftEntry ∧ leftEntry.sourceEntry = some e ∧
      e.occ = leftOcc ∧ e.slot = slot ∧ e.pos = k ∧ owedId ≠ leftId ∧
      udpPullReports answers ++ udpSlotReports out =
        .IpResult (some occ.slot) (.Refused why) :: lefts.map (·.report) := by
  obtain ⟨owedId, owedEntry, atOwed, owns, _, reports⟩ := totals.first_source_ordinal_report initial aligned owed
  obtain ⟨leftId, leftEntry, e, atLeft, live, occEq, slotEq, rank, _⟩ :=
    totals.left_source_ordinal initial aligned at_ source
  exact ⟨owedId, leftId, owedEntry, leftEntry, e, atOwed, owns, atLeft, live, occEq, slotEq, rank,
    exclusive.owed_ne_queued atOwed owns atLeft live, reports⟩

#print axioms PublicUdpOrdinalExclusive.birth
#print axioms PublicUdpOrdinalExclusive.retired_write
#print axioms PublicUdpOrdinalExclusive.owed_ne_queued
#print axioms PublicSourcePullTotals.owed_report_ne_source_left

end StackGlue.Poll
