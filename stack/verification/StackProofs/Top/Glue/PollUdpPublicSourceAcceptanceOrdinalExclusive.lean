import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalSync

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

theorem PublicUdpOrdinalExclusive.source_slow_sync (ledger : List PublicUdpOrdinalEntry)
    (live : UdpLiveCfg) (gone : Usize → Nat) :
    PublicUdpOrdinalExclusive (ledger.map (PublicUdpOrdinalEntry.afterSourceSlowSync live gone)) := by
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
acceptance of a source datagram newly reported by the same slow sync. -/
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


variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The already owed first report and any actual tracked source report of
the subsequent slow-sync removals belong to distinct acceptances. -/
theorem PublicSourceSynced.owed_report_ne_source_drop
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    (initial : history.OnRows udp c₀ facts₀ n ss)
    {ledger : List PublicUdpOrdinalEntry} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged) (exclusive : PublicUdpOrdinalExclusive ledger)
    {occ : PublicSourceOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    (owed : history.refusal = some (occ, why))
    {slot : Usize} {k : Nat} {drop : PublicSourceDrop} {dropOcc : PublicSourceOccurrence}
    (atDrop : (publicSourceDropsAt (pre ++ post) slot)[k]? = some drop) (source : drop.occ = some dropOcc) :
    ∃ (owedId dropId : Nat) (owedEntry dropEntry : PublicUdpOrdinalEntry) (e : PublicSourceEntry)
      (addrs' : Addr) (uPre uSized uDrained uChecked : Udp UM U P Rows Addr) (tMtu : fictionet_layer_tcp.Tcp TM B G C O),
      ledger[owedId]? = some owedEntry ∧ owedEntry.reportOwed = some (occ, why) ∧
      ledger[dropId]? = some dropEntry ∧ dropEntry.sourceEntry = some e ∧
      e.occ = dropOcc ∧ e.slot = slot ∧ e.pos = k ∧ owedId ≠ dropId ∧
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
        (.IpResult (some occ.slot) (.Refused why) :: pre.map (·.report)) (post.map (·.report)) := by
  obtain ⟨owedId, owedEntry, addrs', uPre, uSized, uDrained, uChecked, tMtu, atOwed, owns, _, receipt⟩ :=
    synced.first_source_ordinal_report initial aligned owed
  obtain ⟨dropId, dropEntry, e, original, live, occEq, rowEq, rank, _, _⟩ :=
    synced.drop_source_ordinal initial aligned atDrop source
  exact ⟨owedId, dropId, owedEntry, dropEntry, e, addrs', uPre, uSized, uDrained, uChecked, tMtu, atOwed, owns,
    original, live, occEq, rowEq, rank, exclusive.owed_ne_queued atOwed owns original live, receipt⟩

#print axioms PublicUdpOrdinalExclusive.birth
#print axioms PublicUdpOrdinalExclusive.retired_write
#print axioms PublicUdpOrdinalExclusive.owed_ne_queued
#print axioms PublicSourceSynced.owed_report_ne_source_drop

end StackGlue.Poll
