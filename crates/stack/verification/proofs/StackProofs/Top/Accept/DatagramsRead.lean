import StackProofs.Top.Accept.UdpItemsCrossed
import StackProofs.Top.Glue.PollNetTraceReached

/-! # What UDP did with each datagram at a reached state

`Crossed.datagrams` of the whole-stack statement (`DatagramsRead`, Acceptance/Datagrams.lean): each end on record
is that of one accepted datagram, in order, a datagram ends once, and what passed outside the ordinary run is for
a datagram accepted before. The clause concerns the records (`RecordsOf`) of the model at a reached state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The end the model shows is the end the text reads from the item. -/
theorem finishes {send : PublicUdpSend} {outcome : UdpOutcome} {finish : UdpFinish} {item : UdpEv}
    (shown : outcome.Shown send finish) (is_ : PublicUdpHistoryItem.finish item = some finish) :
    Finishes (datagramOf send) (outcomeOf outcome) item := by
  unfold PublicUdpHistoryItem.finish at is_
  split at is_
  · cases is_
    obtain ⟨asked, ends, front, octets⟩ := shown
    exact .sent asked.asksIp ends ((List.take_append_drop ..).symm.trans (congrArg (· ++ _) front)) octets
  · unfold udpReportFinish at is_
    split at is_ <;> cases is_ <;> cases shown
    · exact .reported _ rfl _ (.inl rfl)
    · exact .refused rfl _ (.inl rfl)
  · unfold udpReportFinish at is_
    split at is_ <;> cases is_ <;> cases shown
    · exact .reported _ rfl _ (.inr rfl)
    · exact .refused rfl _ (.inr rfl)
  · cases is_

/-- A list that goes with the readings of some items goes with the items that have one. -/
theorem forall₂_filter {α β γ : Type} {R : α → γ → Prop} {f : β → Option γ} :
    ∀ {l : List α} {items : List β}, List.Forall₂ R l (items.filterMap f) →
      List.Forall₂ (fun a item => ∃ c, f item = some c ∧ R a c) l (items.filter fun item => (f item).isSome)
  | _, [], goes => by cases goes; exact .nil
  | _, item :: rest, goes => by
    cases is_ : f item with
    | none =>
      rw [List.filterMap_cons_none is_] at goes
      rw [List.filter_cons_of_neg (by simp [is_])]; exact forall₂_filter goes
    | some c =>
      rw [List.filterMap_cons_some is_] at goes
      rw [List.filter_cons_of_pos (by simp [is_])]
      cases goes with | cons first more => exact .cons ⟨c, is_, first⟩ (forall₂_filter more)

/-- The clause for the records of a model the state is reached at. -/
theorem datagrams_read_reached {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) : DatagramsRead r.udpLog r.ended := by
  obtain ⟨crossed, _, crossing, sides⟩ := reached.crossed.upper
  obtain ⟨_, _, -, aligned⟩ := reached.udp.aligned
  obtain ⟨_, ledger, _⟩ := reached.udp.ledger
  refine ⟨?_, ?_, records.udpLog.apart crossing⟩
  · rw [records.udpLog.crossed_eq crossing, records.ended, List.forall₂_map_left_iff,
      List.filter_congr fun item _ => ends_eq item]
    refine (forall₂_filter sides.1).imp fun e item ⟨finish, is_, entry, shown⟩ =>
      ⟨datagramOf entry.accepted, ?_, finishes shown.2 is_⟩
    rw [records.udpLog.accepted_eq, ← aligned.sends, List.map_map, List.getElem?_map, shown.1]; rfl
  · rw [records.ended, List.map_map]; exact ledger.once

end StackAcceptJoin
