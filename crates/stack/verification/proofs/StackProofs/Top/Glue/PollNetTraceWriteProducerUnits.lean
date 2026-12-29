import StackProofs.Top.Glue.PollNetTraceWriteProducerCalls
import StackProofs.Top.Glue.PollNetTraceWriteProducerTrace

/-! # Each unit that a transport gave to IP has one frame

The units are read off the `wrap` calls of the steps. Every `wrap` wrote one frame, so the
units and their frames are paired in order, and the frames between them are those of Link and
of IP's own messages. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant}

/-- The units of the steps are those of their writing calls. -/
theorem units_of_writing {im : IpMemory} {T : Type} (steps : List (IpStepMade im T)) :
    ipCallsUnits (ipCallsOf steps) = (stepsWriting steps).filterMap fun by_ => ipCallUnit by_.2 := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    rw [ipCallsOf, List.flatMap_cons, ipCallsUnits_append, stepsWriting, List.flatMap_cons, List.filterMap_append,
      List.filterMap_map, ← ipCallsUnits_writing step.calls]
    exact congrArg _ ih

/-- A unit comes from a transport's own step. -/
theorem WroteBy.transport {by_ : IpStepKind p.TransportTurn × IpCallAt p.ip} {write : DeviceTransmitFrame p.D}
    {unit : fictionet_interface_datagrams.IpSend U32 Unit × List U8} (wrote : WroteBy p now by_ write)
    (gave : ipCallUnit by_.2 = some unit) : ∃ turn, by_.1.turn = some turn := by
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
  | transport made => cases made with | tcp | udp => exact ⟨_, rfl⟩

end StackGlue.Poll
