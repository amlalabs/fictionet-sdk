import StackProofs.Top.Glue.PollNetTraceWriteProducerCalls
import StackProofs.Top.Glue.PollNetTraceWriteProducerTrace

/-! # Each unit that a transport gave to IP has one frame

The units are read off the `wrap` calls of the steps. Every `wrap` wrote one frame, so the
units and their frames are paired in order, and the frames between them are those of Link and
of IP's own messages. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant}

/-- The units of the steps are those of their writing calls. -/
theorem units_of_writing {R MB : Usize} {T : Type} (steps : List (IpStepMade R MB T)) :
    ipCallsUnits (ipCallsOf steps) = (stepsWriting steps).filterMap fun by_ => ipCallUnit by_.2 := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    rw [ipCallsOf, List.flatMap_cons, ipCallsUnits_append, stepsWriting, List.flatMap_cons, List.filterMap_append,
      List.filterMap_map, ← ipCallsUnits_writing step.calls]
    exact congrArg _ ih

/-- A pairing read through a part of its first list: the second list without the others, in order. -/
theorem forall₂_filterMap {A B C : Type} {R : A → B → Prop} (f : A → Option C) {xs : List A} {ys : List B}
    (both : List.Forall₂ R xs ys) : ∃ some_ : List B, some_.Sublist ys ∧
      List.Forall₂ (fun c b => ∃ a, f a = some c ∧ R a b) (xs.filterMap f) some_ := by
  induction both with
  | nil => exact ⟨[], .slnil, .nil⟩
  | @cons a b _ _ one _ ih =>
    obtain ⟨rest, part, pairs⟩ := ih
    cases here : f a with
    | none => exact ⟨rest, part.cons _, by rw [List.filterMap_cons, here]; exact pairs⟩
    | some c => exact ⟨b :: rest, part.cons_cons _, by rw [List.filterMap_cons, here]; exact .cons ⟨a, here, one⟩ pairs⟩

/-- The frame was written by the `wrap` that a transport's step made for this unit. -/
def WroteUnit (p : PublicProfile) (unit : fictionet_interface_datagrams.IpSend U32 Unit × List U8)
    (frame : time.Instant × DeviceTransmitFrame p.D) : Prop :=
  ∃ by_, ipCallUnit by_.2 = some unit ∧ (by_.1 = .tcp ∨ ∃ turn, by_.1 = .udp turn) ∧ WroteBy p frame.1 by_ frame.2

/-- A unit comes from a transport's own step. -/
theorem WroteBy.transport {by_ : IpStepKind p.UdpTurn × IpCallAt p.R p.MB} {write : DeviceTransmitFrame p.D}
    {unit : fictionet_interface_datagrams.IpSend U32 Unit × List U8} (wrote : WroteBy p now by_ write)
    (gave : ipCallUnit by_.2 = some unit) : by_.1 = .tcp ∨ ∃ turn, by_.1 = .udp turn := by
  obtain ⟨kind, call⟩ := by_
  obtain ⟨writes_, _, _, _, made⟩ := wrote
  cases made with
  | lower _ _ made =>
    cases made with
    | unwritten unsent quiet =>
      have here : ipCallsWriting [call] = [call] := by rw [ipCallsWriting, List.filter_cons, ite_eq_left writes_]; rfl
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
  | transport made => cases made with | tcp => exact .inl rfl | udp => exact .inr ⟨_, rfl⟩

/-- **Every unit has one frame, in order.** The frames left out are Link's own and IP's own. -/
theorem units_written {steps : List (IpStepMade p.R p.MB p.UdpTurn)} {device : List (PublicDeviceCall p.D)}
    (writes : List.Forall₂ (fun by_ frame => WroteBy p frame.1 by_ frame.2) (stepsWriting steps)
      (deviceWrites device)) :
    ∃ frames, frames.Sublist (deviceWrites device) ∧
      List.Forall₂ (WroteUnit p) (ipCallsUnits (ipCallsOf steps)) frames := by
  obtain ⟨frames, part, pairs⟩ := forall₂_filterMap
    (fun by_ : IpStepKind p.UdpTurn × IpCallAt p.R p.MB => ipCallUnit by_.2) writes
  rw [units_of_writing]
  exact ⟨frames, part, pairs.imp fun _ _ ⟨by_, gave, wrote⟩ => ⟨by_, gave, wrote.transport gave, wrote⟩⟩

/-- Over a whole trace: every unit that a transport gave to IP has one frame, in order. -/
theorem PublicTrace.Walked.units {before after : p.State} {trace : PublicTrace p before after}
    {steps : List (IpStepMade p.R p.MB p.UdpTurn)} {entries : List (PublicDeviceEntry p.D)} {device : List (PublicDeviceCall p.D)}
    (walked : trace.Walked steps entries device) : ∃ frames, frames.Sublist (deviceWrites device) ∧
      List.Forall₂ (WroteUnit p) (ipCallsUnits (ipCallsOf steps)) frames := units_written walked.writes

#print axioms units_written
#print axioms PublicTrace.Walked.units

end StackGlue.Poll
