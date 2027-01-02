import StackProofs.Top.Accept.IpHeldStep
import StackProofs.Top.Glue.PollNetTraceStepRowAt
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceWriteProducerPoll

/-! # The steps of UDP in a public call, and the addresses IP has at each

Only a poll has a step of UDP. Along a poll the interface's addressing and `any_ip` stay, and what IP is
configured with is that addressing. So at every step of UDP IP has only addresses the interface shows,
and it gives a header for the datagram the step sends (`PublicStepsMade.udp_source`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- Each step of a walk has its own. -/
theorem _root_.StackGlue.Poll.StepsProduced.step_of {now : fictionet_core.Time} {steps : List (IpStepMade p.ip p.TransportTurn)}
    {dev out : p.D} {entries : List (PublicDeviceEntry p.D)} {device : List (PublicDeviceCall p.D)}
    (walk : StepsProduced p now steps dev entries device out) {step : IpStepMade p.ip p.TransportTurn}
    (here : step ∈ steps) : ∃ dev entries device out, StepProduced p now step dev entries device out := by
  induction walk with
  | done => cases here
  | nothing _ _ ih => exact ih here
  | step one _ ih =>
    rcases List.mem_cons.mp here with rfl | here
    · exact ⟨_, _, _, _, one⟩
    · exact ih here

variable {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- Only a poll has a step of UDP. -/
private theorem polled_of_turn (shown : call.LowerShown seen) {steps : List (IpStepMade p.ip p.TransportTurn)}
    (made : call.IpSteps steps) {turn : p.TransportTurn} {calls : List (IpCallAt p.ip)}
    (here : ⟨.udp turn, calls⟩ ∈ steps) : ∃ prior, PublicPollQuiet before after seen prior call.Tells := by
  cases call with
  | poll | pollEgress | pollIngressSingle | applyRoutes => exact shown
  | setIpAddrs =>
    obtain ⟨_, _, _, -, takes, tells, rfl⟩ := made
    rcases List.mem_append.mp here with here | here
    · rcases takes with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · cases here
      · cases here
      · simp at here
    · rcases tells with ⟨-, rfl⟩ | ⟨-, _, -, _, -, rfl⟩
      · cases here
      · simp at here
  | _ =>
    first
    | (obtain rfl : steps = [] := made; cases here)
    | (obtain rfl : steps = [_] := made; simp at here)

/-- **The source of the datagram a step of UDP sends**: with `any_ip` off, and but for a datagram sent
with the permission to use 0.0.0.0, it is an address the interface shows after the call. -/
theorem _root_.StackGlue.Poll.PublicStepsMade.udp_source {rows : List (PublicStepRow p)}
    (went : PublicStepsMade p rows m seen next) (made : call.IpSteps (rows.map (·.step)))
    (reached : PublicReached p before m) (shown : call.LowerShown seen)
    (held : HeldIn before.ifaceState.stack.ip (heldBy before.ifaceState.cx.asked)) {row : PublicStepRow p}
    (listed : row ∈ rows) {turn : p.TransportTurn} {calls : List (IpCallAt p.ip)} (is : row.step = ⟨.udp turn, calls⟩)
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {wire : List U8}
    (unit_ : (request, wire) ∈ ipCallsUnits calls) (ready : request.initializing = false) :
    before.ifaceState.stack.ip.host.config.any_ip = true ∨ HoldsNow after.ifaceState.cx.asked request.source := by
  have here : ⟨.udp turn, calls⟩ ∈ rows.map (·.step) := List.mem_map.mpr ⟨row, listed, is⟩
  obtain ⟨_, quiet⟩ := polled_of_turn shown made here
  have commits := PublicCall.commits_held call reached shown
  obtain ⟨first, during, rest, rfl, follows, -, -, stands⟩ := went.models.row_at listed
  obtain ⟨_, turned⟩ := stands.starts turn (by rw [is]; rfl)
  have early {e : IpLayerTop.IpNativeRoutedEv} (at_ : e ∈ PublicObservation.ipSteps first) :
      e ∈ PublicObservation.ipSteps (first ++ (during ++ rest)) := by
    rw [PublicObservation.ipSteps, List.filterMap_append]
    exact List.mem_append_left _ at_
  rw [quiet.addressing] at commits ⊢
  have mine := held.carried reached turned follows.base follows.ipLog fun change at_ => commits change (early at_)
  have on := any_ip_carried reached turned follows.base follows.ipLog fun e at_ => quiet.noIpSetting e (early at_)
  obtain ⟨_, _, walked⟩ := call.walked made
  obtain ⟨now, walk, -⟩ := walked.walk
  obtain ⟨_, _, _, _, one⟩ := walk.step_of here
  have header : ∃ head, (∃ next, (StackDriven.Prepare.ipTakes p.ip).LayerInst.header turn.iface.stack.ip request =
      ok (.Now head, next)) ∨ fictionet_layer_ip.Ip.header_inside (StackEffect.Tx.ipMem p.ip)
        turn.iface.stack.ip request = ok (.Now head) := by
    rw [← ipCallsUnits_writing] at unit_
    cases one with
    | still _ kind_ => rcases kind_ with is | is | ⟨_, is⟩ | is | ⟨_, is⟩ | ⟨_, is⟩ | is <;> cases is
    | transport sent =>
      cases sent with
      | udp _ _ _ made =>
        cases made with
        | unwritten _ none_ => rw [none_] at unit_; cases unit_
        | wrap _ header _ _ _ _ one _ unitOf _ =>
          simp only [one, ipCallsUnits, List.filterMap_cons, unitOf, List.filterMap_nil, List.mem_singleton,
            Prod.mk.injEq] at unit_
          obtain ⟨rfl, -⟩ := unit_
          exact ⟨_, .inl ⟨_, header⟩⟩
        | crossed _ header _ _ one unitOf =>
          simp only [one, ipCallsUnits, List.filterMap_cons, unitOf, List.filterMap_nil, List.mem_singleton,
            Prod.mk.injEq] at unit_
          obtain ⟨rfl, -⟩ := unit_
          exact ⟨_, .inr header⟩
  obtain ⟨_, header⟩ := header
  rw [← on]
  exact mine.source turned header ready

#print axioms PublicStepsMade.udp_source

end StackAccept
