import StackProofs.Top.Glue.PollNetTraceReplay

/-! # What a whole trace says of its datagrams, control messages and frames

Each clause reads the ordered observations of the trace, with the model it starts or
ends at where the rule needs the settings or what is still queued. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll.PublicProfile

variable (p : PublicProfile)

/-- The IP layer the model ends at is that of the last state. -/
structure OwedOutputsValid (state : p.State) (initial final : PublicModel p) (seen : List (PublicObservation p)) :
    Prop where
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
  read : ∃ crossed, PublicUdpCrossing [] final.udp.log crossed ∧ UdpEndsRead final.accepted final.ended crossed
  /-- `owing` is the ordinary datagram whose report `state` still holds in its one slot. -/
  ledger : ∃ owing, UdpLedger final.accepted final.ended owing ∧
    UdpOrdinaryOwing state.sockets.udp.udp final.accepted final.udp.refusal owing

/-- The frames Link and the device count are the same, in the same order. -/
def DeviceFramesValid (seen : List (PublicObservation p)) : Prop :=
  linkDeviceFrames (PublicObservation.links seen) = PublicObservation.deviceLinkFrames seen

variable {p}

theorem OwedOutputsValid.of_reached {state : p.State} {initial final : PublicModel p}
    {seen : List (PublicObservation p)} (follows : initial.Follows seen final)
    (reached : PublicReached p state final) : p.OwedOutputsValid state initial final seen where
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
    obtain ⟨_, _, _, _, _, crossed, _, below, reads, _⟩ := reached.crossed
    exact ⟨crossed, below, reads⟩
  ledger := reached.udp.ledger.imp fun _ held => ⟨held.1, held.2.1⟩

#print axioms OwedOutputsValid.of_reached
#print axioms TransportRoutesValid.of_reached
#print axioms UdpAcceptedOutcomes.of_reached

end StackGlue.Poll.PublicProfile
