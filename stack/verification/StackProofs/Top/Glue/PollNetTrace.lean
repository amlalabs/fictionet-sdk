import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceOutcomes
import StackProofs.Top.Glue.PollNetTraceSentDatagrams
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceDeviceChronologyFold

/-! # Every finite sequence of public calls of a network

The theorem follows any sequence of calls from the state the constructors made. It
rests on one law for the constructors (`PollNetTraceStartReached`) and one for each call
(`PollNetTraceStep*`). The laws still open are the warnings of this build. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem public_net_trace_correspondence (p : PublicProfile) {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final) :
    ∃ initialModel finalModel events steps rows,
      p.InitialModel start initialModel ∧
      PublicReached p initial initialModel ∧
      PublicReplay p calls initialModel finalModel events ∧
      PublicReached p final finalModel ∧
      calls.IpSteps steps ∧ (∀ other, calls.IpSteps other → other = steps) ∧
      rows.map (·.step) = steps ∧ PublicStepsMade p rows initialModel events finalModel ∧
      p.OwedOutputsValid final initialModel finalModel events ∧
      p.TransportRoutesValid initialModel events ∧
      p.UdpAcceptedOutcomes final initialModel finalModel events ∧
      p.OwedControlOutcomes steps initialModel finalModel events ∧
      p.DeviceFramesValid events ∧
      p.SentDatagramsWritten calls rows initialModel finalModel events := by
  obtain ⟨model, fresh, reached⟩ := public_net_constructed_reached start
  obtain ⟨last, events, _, _, ordered, done⟩ :=
    public_trace_ordered_replays (fun call _ reached _ => public_call_steps call reached) calls reached
  have replay := ordered.replay
  obtain ⟨rows, listed, made⟩ := replay.ipSteps
  exact ⟨model, last, events, _, rows, fresh, reached, replay, done, listed, fun _ other => other.one listed, rfl, made,
    .of_reached replay.follows done, .of_reached replay.follows done, .of_reached replay.follows done,
    .of_steps replay.follows made reached done, replay.frames,
    SentDatagramsWritten.of_ordered ordered listed made.ends⟩

end StackGlue.Poll
