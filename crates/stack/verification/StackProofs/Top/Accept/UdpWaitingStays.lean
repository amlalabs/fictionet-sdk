import StackProofs.Acceptance.Refused
import StackProofs.Top.Accept.UdpItemsCrossed

/-! # The oldest datagram that waits stays the oldest until it ends

UDP accepts datagrams behind those it has, and one that ended does not come back (`UdpGrown`). -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {r later : Records} {slot : Usize} {x : Nat × Datagram} {others : List (Nat × Datagram)}

/-- `later` has the datagrams of `r` accepted and ended, and may have more. -/
structure UdpGrown (r later : Records) : Prop where
  accepted : acceptedIn r.udpLog <+: acceptedIn later.udpLog
  ended : r.ended.map Prod.fst ⊆ later.ended.map Prod.fst

theorem waiting_read (waits : x ∈ waiting r slot) :
    (acceptedIn r.udpLog)[x.1]? = some x.2 ∧ x.2.slot = slot ∧ x.1 ∉ r.ended.map Prod.fst := by
  obtain ⟨numbered, is_⟩ := List.mem_filter.mp waits
  obtain ⟨_, here, rfl⟩ := List.mem_map.mp numbered
  exact ⟨List.mem_zipIdx_iff_getElem?.mp here, of_decide_eq_true is_⟩

theorem UdpGrown.oldest (grown : UdpGrown r later) (first : waiting r slot = x :: others)
    (open_ : x.1 ∉ later.ended.map Prod.fst) : ∃ others, waiting later slot = x :: others := by
  obtain ⟨more, is_⟩ := grown.accepted
  have here := waiting_read (first.symm ▸ List.mem_cons_self)
  obtain ⟨before, _, split, gone, -⟩ := List.filter_eq_cons_iff.mp first
  unfold waiting
  rw [← is_, List.zipIdx_append, List.map_append, split, List.append_assoc, List.cons_append, List.filter_append,
    List.filter_eq_nil_iff.mpr fun y there stays => gone y there ?_, List.nil_append, List.filter_cons,
    ite_eq_left (decide_eq_true ⟨here.2.1, open_⟩)]
  · exact ⟨_, rfl⟩
  · have ⟨same, stays⟩ := of_decide_eq_true stays
    exact decide_eq_true ⟨same, stays ∘ (grown.ended ·)⟩

variable {p : PublicProfile} {n : Nat} {state : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}

theorem RecordsOf.udp_grown (records : RecordsOf n m r) (records' : RecordsOf n next later) (follows : m.Follows seen next) :
    UdpGrown r later where
  accepted := by
    rw [records.udpLog.accepted_eq, records'.udpLog.accepted_eq, follows.udpLog, PublicUdpLog.sends_append, List.map_append]
    exact List.prefix_append ..
  ended := by
    rw [records.ended, records'.ended, follows.ended, List.map_append, List.map_append]
    exact List.subset_append_left ..

/-- The histories of a model that public calls reach are records. -/
theorem _root_.StackGlue.Poll.PublicReached.has_records (reached : PublicReached p state m) (started : n ≤ m.linkLog.length) :
    ∃ r, RecordsOf n m r := by
  obtain ⟨_, _, crossing, -⟩ := reached.crossed.upper
  obtain ⟨items, reads, -⟩ := UdpItemsOf.of_crossing crossing
  exact ⟨{ linkLog := _, linkEvents := _, ipLog := _, ipEvents := _, tcpLog := _, tcpEvents := _, udpRun := _
           udpLog := items, ended := _ }, started, rfl, rfl, rfl, rfl, rfl, rfl, rfl, reads, rfl⟩

#print axioms UdpGrown.oldest

end StackAccept
