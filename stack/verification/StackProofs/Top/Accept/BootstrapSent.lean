import StackProofs.Top.Accept.BootstrapHeld

/-! # A datagram that went from 0.0.0.0 in a call could go before it

The step that sent it names its place in the queue and the permission on the table the step started
with (`PublicStepSent`). No permission is given between the call's start and that step, so the
datagram could go when the call started. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open StackAccept (asksPermission noPermit_of_saw shownBy)

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- The model a row starts from goes on from the first one by the first part of what was seen. -/
theorem PublicStepRows.upTo {rows : List (PublicStepRow p)} (models : PublicStepRows p rows m seen next)
    {i : Nat} {row : PublicStepRow p} (here : rows[i]? = some row) :
    ∃ first rest, seen = first ++ rest ∧ m.Follows first row.before ∧ row.Stands := by
  induction models generalizing i with
  | done => simp at here
  | step follows made stands _ ih =>
    cases i with
    | zero => obtain rfl := Option.some.inj here; exact ⟨_, _, rfl, follows, stands⟩
    | succ i =>
      obtain ⟨first, rest, rfl, more, stands⟩ := ih here
      exact ⟨_, rest, by simp only [List.append_assoc], follows.trans (made.trans more), stands⟩

/-- **What a call sent from 0.0.0.0 could go when the call started**, if it was accepted by then. -/
theorem PublicCall.Valid.sent_goes {call : PublicCall p before after} (valid : call.Valid p m next seen)
    (saw : call.Saw m next seen) (reached : PublicReached p before m) {id : Nat} {wire : List U8}
    (sent : (id, .sent wire) ∈ PublicObservation.udpEnds seen) {entry : PublicUdpOrdinalEntry}
    (read : m.accepted[id]? = some entry) (check : entry.accepted.check = .Unspecified) :
    UdpGoes p before.sockets m.accepted id := by
  obtain ⟨rows, steps, made⟩ := valid.ipSteps
  obtain ⟨j, at_⟩ := List.getElem?_of_mem sent
  have since : PublicSentSince m next (m.ended.length + j) id wire :=
    ⟨by rw [valid.follows.ended, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]; exact at_,
      Nat.le_add_right ..⟩
  obtain ⟨place, sent_, _, _⟩ := made.ends.sent
  obtain ⟨row, here, ⟨turn, calls, send, request, step, _, _, _, _, readSend, _, _, asks⟩, _, kept, _⟩ := sent_ since
  have up : ∀ {x : List PublicUdpSend} {v}, x <+: next.accepted.map (·.accepted) → x[id]? = some v →
      (next.accepted.map (·.accepted))[id]? = some v := by
    rintro x v ⟨tail, whole⟩ at_
    rw [← whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]
    exact at_
  have same_ : send = entry.accepted := Option.some.inj ((up kept readSend).symm.trans
    (up made.ends.accepted (by rw [List.getElem?_map, read]; rfl)))
  obtain ⟨_, _, _, _, _, t, entry', _, _, _, prepared, place', _⟩ := asks (by rw [same_]; exact check)
  obtain ⟨first, rest, rfl, follows, stands⟩ := made.models.upTo here
  obtain ⟨⟨dev, there⟩, _⟩ := stands turn calls step
  have no : asksPermission (shownBy call) = false := by
    cases call with
    | permitBootstrap =>
      obtain rfl : rows = [] := List.map_eq_nil_iff.mp steps
      simp at here
    | _ => rfl
  refine reached.goes_between there follows (fun item at_ => noPermit_of_saw no saw item ?_)
    (List.getElem?_eq_some_iff.mp read).1
    ⟨entry', t, place'.read, place'.queued, prepared.may.1.1, prepared.may.1.2⟩
  rw [PublicObservation.udps_append, PublicUdpLog.model_append]
  exact List.mem_append_left _ at_

#print axioms PublicCall.Valid.sent_goes

end StackGlue.Poll
