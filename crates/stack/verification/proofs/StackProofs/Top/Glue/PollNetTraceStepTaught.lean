import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceStepLowerShown

/-! # Each pair a call teaches Link comes after an event with a time

Only `learnNeighbour4` teaches a pair. It moves Link's clock to the stack's first, which logs a tick. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem TaughtLate.of_quiet {cfg : _root_.Link.Calls.Config} {log : List LinkConfigEv}
    (quiet : ∀ e ∈ log, LinkEvQuiet e) : TaughtLate cfg log :=
  .of_none fun _ _ _ there => (quiet _ there).2.1 _ _ _ rfl

theorem LearnShownWithForget.taughtLate {R MB : Usize} {s s' : stackOn! lm R MB}
    {medium : fictionet_layer_link.Medium} {address : U32} {mac : Std.Array U8 6#usize} {events : List LinkConfigEv}
    (shown : LearnShownWithForget medium s s' address mac events)
    (cfg : _root_.Link.Calls.Config) : TaughtLate cfg events := by
  cases medium with
  | Ip => obtain rfl : events = [] := shown; exact .nil
  | Ethernet =>
    obtain ⟨own, ⟨_, tick⟩, ⟨_, rfl⟩ | ⟨_, forgot, rfl, _⟩⟩ := shown
    · exact .of_none (by simp)
    · have before : TaughtLate cfg (own.map .normal ++ [.directLearn4 address mac s.last_now]) :=
        .taught (by simp) ⟨_, List.mem_map_of_mem tick, by intro none_; cases none_⟩ _ _ _
      exact before.append (.of_none (by simp))

/-- What one call adds to the log. -/
theorem taught_late_of_shown {before after : p.State} {call : PublicCall p before after}
    {seen : List (PublicObservation p)} (shown : call.LowerShown seen) (cfg : _root_.Link.Calls.Config) :
    TaughtLate cfg (PublicObservation.linkSteps seen) := by
  cases call with
  | poll | pollEgress | pollIngressSingle | applyRoutes =>
    exact TaughtLate.of_quiet fun e there => (shown.choose_spec.linkNormal e there).quiet
  | setIpAddrs => exact TaughtLate.of_quiet shown.2.1
  | setHardwareAddr =>
    rcases shown.2 with none_ | ⟨_, _, -, -, one⟩
    · exact none_ ▸ .nil
    · exact one ▸ .of_none (by simp [setAddressEv])
  | learnNeighbour4 => exact shown.2.taughtLate cfg
  | _ => exact shown.1 ▸ .nil

#print axioms taught_late_of_shown

end StackGlue.Poll
