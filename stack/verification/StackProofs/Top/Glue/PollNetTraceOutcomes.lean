import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollNetTraceOwedCalls

/-! # What a whole trace says of its datagrams, control messages and frames

Each clause reads the ordered observations of the trace, with the model it starts or
ends at where the rule needs the settings or what is still queued. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll.PublicProfile

variable (p : PublicProfile)

/-- The control messages IP made. The book at the end comes from the one at the start by
the native calls of IP, in order, and is that of the last state. In it each message has a number and
its writer, and left once or is still owed; each one sent had a source and a next hop the
rules allowed when it was made or last checked again, with the settings of that moment (a route
that only expired since does not ask for a new check); and the ones sent are those of IP's whole log, with the same clock, octets, TOS and next hop. -/
structure OwedOutputsValid (state : p.State) (initial final : PublicModel p) (seen : List (PublicObservation p)) :
    Prop where
  goesOn : initial.owed.GoesOn final.owed
  valid : PublicOwedAt state.ifaceState.stack.ip (initial.ipLog ++ PublicObservation.ipSteps seen) final.owed

/-- Each TCP or UDP packet went where the routes in force at its time send it. -/
def TransportRoutesValid (initial : PublicModel p) (seen : List (PublicObservation p)) : Prop :=
  NativeTransportRouteHistory initial.base.ipCfg [] [] [] publicInitialSix initial.base.ipStart
    (initial.ipLog ++ PublicObservation.ipSteps seen)

/-- Each datagram a call accepted, in the order accepted, is queued, owed a report, or
ended once: written, or refused by UDP, or refused by what is below it. A refusal has its
reason; `UdpOutcome` says which of them a program can see. -/
structure UdpAcceptedOutcomes (state : p.State) (initial final : PublicModel p) (seen : List (PublicObservation p)) :
    Prop where
  accepted : final.accepted.map (·.accepted) = initial.udp.log.sends ++ (PublicObservation.udps seen).sends
  ended : final.ended = initial.ended ++ PublicObservation.udpEnds seen
  /-- Each end is the item UDP passed when it was done with that datagram, in order: the
  unit it wrote for IP, or the report, with its reason, to the socket set. -/
  read : ∃ crossed, PublicUdpCrossing final.udp.log crossed ∧ UdpEndsRead final.accepted final.ended crossed
  /-- `owing` is the ordinary datagram whose report `state` still holds in its one slot. -/
  ledger : ∃ owing, UdpLedger final.accepted final.ended owing ∧
    UdpOrdinaryOwing state.sockets.udp.udp final.accepted final.udp.refusal owing

/-- Each control message IP made has a number, by when it was made, and is once among those
that left or once among those still owed, in order, in the book at the end. It left sent,
or for a reason the book names, and kept the octets and the class it was made with. The ones sent are, in
order, those IP's whole log sends.

All this came of the native calls of IP that stand in `steps`, the trace's one list. One row
for each call has the book before and after it. A message made since the start was appended by the
literal run of its writer within the one row that its number names, on the host reached there; one
that left since, left within the one row that its place names, with that call's reason. -/
structure OwedControlOutcomes (steps : List (IpStepMade p.R p.MB p.UdpTurn)) (initial final : PublicModel p)
    (seen : List (PublicObservation p)) : Prop where
  byCalls : ∃ rows, IpOwedRows rows initial.owed.ip initial.owed.book final.owed.ip final.owed.book ∧
      rows.map (·.call) = ipCallsOf steps ∧
      (∀ entry ∈ final.owed.book.entries, initial.owed.book.births ≤ entry.id →
        ∃ index row, IpOwedRows.Passes rows (·.births) entry.id index row ∧ ∃ host after was is_,
          IpOwedWithin row.call row.call.before.host row.call.after.host row.book row.next host after was is_ ∧
            entry.MadeAt row.call host after was is_) ∧
      ∀ (k : Nat) (gone : IpOwedLeft), final.owed.book.left[k]? = some gone → initial.owed.book.left.length ≤ k →
        ∃ index row, IpOwedRows.Passes rows (·.left.length) k index row ∧ ∃ host after was is_,
          IpOwedWithin row.call row.call.before.host row.call.after.host row.book row.next host after was is_ ∧
            was.left.length ≤ k ∧ is_.left[k]? = some gone ∧ gone.By row.call
  once : (final.owed.book.left.map (·.entry.id) ++ final.owed.book.pending.map (·.id)).Perm
    (List.range final.owed.book.births)
  order : (final.owed.book.pending.map (·.id)).Pairwise (· < ·)
  kept : ∀ entry ∈ final.owed.book.left.map (·.entry) ++ final.owed.book.pending,
    entry.frame.bytes = entry.made.bytes ∧ entry.frame.tos = entry.made.tos
  sent : final.owed.book.sent = ipOwedOutputs (initial.ipLog ++ PublicObservation.ipSteps seen)

/-- The frames Link and the device count are the same, in the same order. -/
def DeviceFramesValid (seen : List (PublicObservation p)) : Prop :=
  linkDeviceFrames (PublicObservation.links seen) = PublicObservation.deviceLinkFrames seen

variable {p}

theorem OwedOutputsValid.of_reached {state : p.State} {initial final : PublicModel p}
    {seen : List (PublicObservation p)} (follows : initial.Follows seen final)
    (reached : PublicReached p state final) : p.OwedOutputsValid state initial final seen where
  goesOn := follows.owed
  valid := by rw [← follows.ipLog]; exact reached.lower.owed

theorem TransportRoutesValid.of_reached {state : p.State} {initial final : PublicModel p}
    {seen : List (PublicObservation p)} (follows : initial.Follows seen final)
    (reached : PublicReached p state final) : p.TransportRoutesValid initial seen := by
  have routes : NativeTransportRouteHistory final.base.ipCfg [] [] [] publicInitialSix final.base.ipStart
      final.ipLog := by
    rcases reached.lower.lower with staged | still
    · exact staged.ip.transport_route_history
    · exact still.ip.transport_route_history
  rw [follows.base, follows.ipLog] at routes
  exact routes

theorem UdpAcceptedOutcomes.of_reached {state : p.State} {initial final : PublicModel p}
    {seen : List (PublicObservation p)} (follows : initial.Follows seen final)
    (reached : PublicReached p state final) : p.UdpAcceptedOutcomes state initial final seen where
  accepted := by
    obtain ⟨_, _, _, aligned⟩ := reached.udp.aligned
    rw [aligned.sends, follows.udpLog]
    simp [PublicUdpLog.sends]
  ended := follows.ended
  read := by
    obtain ⟨_, _, _, _, crossed, _, below, reads, _⟩ := reached.crossed
    exact ⟨crossed, below, reads⟩
  ledger := reached.udp.ledger

theorem OwedControlOutcomes.of_steps {first last : p.State} {rows : List (PublicStepRow p)}
    {initial final : PublicModel p} {seen : List (PublicObservation p)} (follows : initial.Follows seen final)
    (made : PublicStepsMade p rows initial seen final) (start : PublicReached p first initial)
    (reached : PublicReached p last final) : p.OwedControlOutcomes (rows.map (·.step)) initial final seen where
  byCalls := by
    obtain ⟨rows, run, named⟩ := made.ran.book.with_rows
    exact ⟨rows, run, named,
      run.made (by rw [start.lower.owed.layer]; exact start.lower.owed.here), run.left⟩
  once := reached.lower.owed.here.names
  order := reached.lower.owed.here.order
  kept entry here := by
    have decided : entry.Decided := by
      rcases List.mem_append.mp here with left | pending
      · obtain ⟨gone, at_, rfl⟩ := List.mem_map.mp left
        exact reached.lower.owed.here.decidedLeft gone at_
      · exact reached.lower.owed.here.decided entry pending
    exact ⟨decided.bytes, decided.tos⟩
  sent := by rw [← follows.ipLog]; exact reached.lower.owed.sent

#print axioms OwedOutputsValid.of_reached
#print axioms TransportRoutesValid.of_reached
#print axioms UdpAcceptedOutcomes.of_reached
#print axioms OwedControlOutcomes.of_steps

end StackGlue.Poll.PublicProfile
