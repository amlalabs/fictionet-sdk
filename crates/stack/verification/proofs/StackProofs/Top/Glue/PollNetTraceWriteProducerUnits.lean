import StackProofs.Top.Glue.PollNetTraceWriteProducerCalls
import StackProofs.Top.Glue.PollNetTraceWriteProducerTrace

/-! # Each unit that a transport gave to IP has one frame, or stayed inside the host

The units are read off the calls of the steps. Every `wrap` wrote one frame, so the
units that left and their frames are paired in order, and the frames between them are those of Link and
of IP's own messages. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time}

/-- A unit of the steps is that of a call with a frame, or of one whose packet stayed inside the host. -/
theorem unit_given {im : IpMemory} {T : Type} {steps : List (IpStepMade im T)}
    {unit : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading × List U8} (here : unit ∈ ipCallsUnits (ipCallsOf steps)) :
    ∃ step ∈ steps, ∃ call ∈ step.calls, ipCallUnit call = some unit ∧
      ((step.kind, call) ∈ stepsWriting steps ∨ ∃ room written, call.op = .crosses unit.1 room written) := by
  obtain ⟨call, made, gave⟩ := List.mem_filterMap.mp here
  obtain ⟨step, listed, among⟩ := List.mem_flatMap.mp made
  refine ⟨step, listed, call, among, gave, ?_⟩
  cases frames : call.op.frames with
  | true =>
    exact .inl (List.mem_flatMap.mpr ⟨step, listed, List.mem_map.mpr ⟨_, mem_ipCallsFraming among frames, rfl⟩⟩)
  | false => exact .inr (ipCallUnit_unframed frames gave)

/-- Only a transport's step has a call whose packet stays inside the host. -/
theorem StepsProduced.crossing {steps : List (IpStepMade p.ip p.TransportTurn)} {dev out : p.D}
    {entries : List (PublicDeviceEntry p.D)} {device : List (PublicDeviceCall p.D)}
    (walk : StepsProduced p now steps dev entries device out) {step : IpStepMade p.ip p.TransportTurn} (listed : step ∈ steps)
    {call : IpCallAt p.ip} (among : call ∈ step.calls) {request room written} (op : call.op = .crosses request room written) :
    ∃ turn, step.kind.turn = some turn := by
  induction walk with
  | done => cases listed
  | nothing _ _ ih => exact ih listed
  | step one _ ih =>
    refine (List.mem_cons.mp listed).elim (fun same => ?_) ih
    subst same
    have writes : call ∈ ipCallsWriting step.calls := List.mem_filter.mpr ⟨among, by rw [op]; rfl⟩
    cases one with
    | still _ _ none_ | frame _ _ none_ => rw [none_] at writes; cases writes
    | lower _ _ made =>
      cases made with
      | unwritten _ none_ => rw [none_] at writes; cases writes
      | link _ one | ip _ one => rw [one] at writes; cases List.mem_singleton.mp writes; cases op
    | transport made => cases made <;> exact ⟨_, rfl⟩

/-- A unit comes from a transport's own step. -/
theorem WroteBy.transport {by_ : IpStepKind p.TransportTurn × IpCallAt p.ip} {write : DeviceTransmitFrame p.D}
    {unit : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading × List U8} (wrote : WroteBy p now by_ write)
    (gave : ipCallUnit by_.2 = some unit) : ∃ turn, by_.1.turn = some turn := by
  obtain ⟨kind, call⟩ := by_
  obtain ⟨writes_, _, _, _, made⟩ := wrote
  cases made with
  | lower _ _ made =>
    cases made with
    | unwritten unsent quiet =>
      have here := ipCallsFraming_alone writes_
      rw [here] at quiet; cases quiet
    | link _ one =>
      have same : ipCallsWriting [call] = [_] := one
      have here : _ ∈ [call] := (List.mem_filter.mp (by rw [← ipCallsWriting, same]; exact .head _)).1
      rw [← List.mem_singleton.mp here] at gave
      cases gave
    | ip _ one =>
      have same : ipCallsWriting [call] = [_] := one
      have here : _ ∈ [call] := (List.mem_filter.mp (by rw [← ipCallsWriting, same]; exact .head _)).1
      rw [← List.mem_singleton.mp here] at gave
      cases gave
  | transport made => cases made with | tcp | udp => exact ⟨_, rfl⟩

end StackGlue.Poll
