import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNetTraceWriteProducerPosition
import StackProofs.Top.Glue.PollNetTraceIpPollsRan
import StackProofs.Top.Glue.PollNetTraceDeviceChronologyFold
import StackProofs.Top.Glue.PollNativeGivenSetters

/-! # Every frame of a trace has one producer

The walks of the public calls, one after the other. The steps are those of `PublicCall.IpSteps`
and the raw entries those that each call leaves on the recording device, so a trace has one walk. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

local notation "Steps" => List (IpStepMade p.R p.MB p.TransportTurn)
local notation "Entries" => List (PublicDeviceEntry p.D)
local notation "DeviceCalls" => List (PublicDeviceCall p.D)

/-- The walk of a trace: the steps, the raw entries and their calls of each public call, in order. -/
inductive PublicTrace.Walked : {before after : p.State} → PublicTrace p before after → Steps → Entries →
    DeviceCalls → Prop
  | nil (state : p.State) : PublicTrace.Walked (.nil state) [] [] []
  | cons {before middle after : p.State} {call : PublicCall p before middle} {rest : PublicTrace p middle after}
      {head steps : Steps} {entries more : Entries} {device calls : DeviceCalls} (made : call.IpSteps head)
      (walk : call.Walked head entries device) (continued : PublicTrace.Walked rest steps more calls) :
      PublicTrace.Walked (.cons call rest) (head ++ steps) (entries ++ more) (device ++ calls)

/-- Every public call has its steps. -/
theorem PublicCall.steps_listed {before after : p.State} (call : PublicCall p before after) :
    ∃ steps, call.IpSteps steps := by
  cases call with
  | poll _ _ _ ran => exact (poll_steps ran).imp fun _ made => made.1
  | pollEgress _ _ _ ran => exact (poll_egress_steps ran).imp fun _ made => made.1
  | pollIngressSingle _ _ _ ran => exact (poll_ingress_single_steps ran).imp fun _ made => made.1
  | setIpAddrs cidrs answer _ _ ran =>
    obtain ⟨given, gives, tells⟩ := StackEffect.set_ip_addrs_ran ran
    obtain ⟨taking, made⟩ : ∃ steps, AddressSteps before.ifaceState cidrs answer given steps := by
      rcases set_ip_addrs_made gives with ⟨refused, -, -⟩ |
        ⟨addrs, v4, n4, v6, n6, routing, _, listed, split, fits, routed, ⟨holds, -, -⟩ | ⟨other, -⟩, -⟩
      · exact ⟨[], Or.inl ⟨refused, rfl⟩⟩
      · exact ⟨[], Or.inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, fits, routed, .inl ⟨holds, rfl⟩⟩⟩
      · exact ⟨_, Or.inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, fits, routed, .inr ⟨other, rfl⟩⟩⟩
    rcases tells with ⟨refused, -, -⟩ | ⟨accepted, tells⟩
    · exact ⟨_, given, taking, [], gives, made, .inl ⟨refused, rfl⟩, rfl⟩
    · obtain ⟨telling, told, -⟩ := tell_ip_addrs_steps tells
      exact ⟨_, given, taking, telling, gives, made, .inr ⟨accepted, told⟩, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- Every trace walks. This asks for no law and no reached state. -/
theorem public_trace_walked {before after : p.State} (trace : PublicTrace p before after) :
    ∃ steps entries device, trace.Walked steps entries device := by
  induction trace with
  | nil state => exact ⟨[], [], [], .nil state⟩
  | cons call _ ih =>
    obtain ⟨head, made⟩ := call.steps_listed
    obtain ⟨entries, device, walk⟩ := call.walked made
    obtain ⟨steps, more, calls, rest⟩ := ih
    exact ⟨_, _, _, .cons made walk rest⟩

variable {before after : p.State} {trace : PublicTrace p before after} {steps : List (IpStepMade p.R p.MB p.TransportTurn)}
variable {entries : List (PublicDeviceEntry p.D)} {device : List (PublicDeviceCall p.D)}

/-- A trace has one list of steps and one list of raw entries. -/
theorem PublicTrace.Walked.one {steps' : Steps} {entries' : Entries} {device' : DeviceCalls}
    (first : trace.Walked steps entries device) (second : trace.Walked steps' entries' device') :
    steps = steps' ∧ entries = entries' := by
  induction first generalizing steps' entries' device' with
  | nil => cases second; exact ⟨rfl, rfl⟩
  | cons made walk _ ih =>
    cases second with
    | cons made' walk' rest' =>
      obtain ⟨rfl, rfl⟩ := ih rest'
      rw [made.one made', walk.order.unique walk'.order]
      exact ⟨rfl, rfl⟩

/-- The raw entries run from the device before the trace to the one after it. -/
theorem PublicTrace.Walked.order (walked : trace.Walked steps entries device) :
    PublicDeviceOrder p.driver before.dev entries device after.dev := by
  induction walked with
  | nil state => exact .done state.dev
  | cons _ walk _ ih =>
    obtain ⟨_, walk, _⟩ := walk.walk
    exact walk.order.1.append ih

/-- **Each frame of the trace has exactly one producer and each producer exactly one frame**: the writing
calls of the steps and the frames written are paired index by index. -/
theorem PublicTrace.Walked.writes (walked : trace.Walked steps entries device) :
    List.Forall₂ (fun by_ frame => WroteBy p frame.1 by_ frame.2) (stepsWriting steps) (deviceWrites device) := by
  induction walked with
  | nil => exact .nil
  | cons _ walk _ ih =>
    obtain ⟨_, walk, _⟩ := walk.walk
    have head := walk.writes.imp fun _ _ ⟨same, wrote⟩ => same ▸ wrote
    have both := List.rel_append head ih
    rw [stepsWriting, List.flatMap_append, deviceWrites, List.filterMap_append]
    exact both

/-- Those frames are the ones that the raw entries hold. -/
theorem PublicTrace.Walked.frames (walked : trace.Walked steps entries device) :
    (deviceWrites device).map (fun frame => (frame.1, frame.2.operation.len.val, frame.2.operation.emitted.val)) =
      entryWrites entries := walked.order.writes

/-- The frames of one list of device calls: time, length and octets. -/
def writtenFrames {D : Type} (device : List (PublicDeviceCall D)) : List (time.Instant × Nat × List U8) :=
  (deviceWrites device).map fun frame => (frame.1, frame.2.operation.len.val, frame.2.operation.emitted.val)

/-- The model's replay with the recorded entries has the raw entries of the walk, call by call, and the
same frames at the same indices. -/
theorem PublicOrderedReplay.walked {Holds : p.State → PublicModel p → List (PublicObservation p) → Prop}
    {start last : PublicModel p} {seen : List (PublicObservation p)} {rows : List Entries} {calls : DeviceCalls}
    (ordered : PublicOrderedReplay p Holds trace start last seen rows calls)
    (walked : trace.Walked steps entries device) :
    rows.flatten = entries ∧ writtenFrames calls = writtenFrames device := by
  have same : rows.flatten = entries := by
    have orders := ordered.orders
    clear ordered
    induction walked generalizing rows with
    | nil => rw [show rows = [] from orders]; rfl
    | cons _ walk _ ih =>
      obtain ⟨_, _, rfl, here, more⟩ := orders
      rw [List.flatten_cons, ih more, here.unique walk.order]
  refine ⟨same, ?_⟩
  have first := ordered.order.writes
  rw [same] at first
  exact first.trans walked.order.writes.symm

#print axioms public_trace_walked
#print axioms PublicTrace.Walked.one
#print axioms PublicTrace.Walked.order
#print axioms PublicTrace.Walked.writes
#print axioms PublicOrderedReplay.walked

end StackGlue.Poll
