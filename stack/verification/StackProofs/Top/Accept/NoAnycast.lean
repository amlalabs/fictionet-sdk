import LinkLayer.Top.Ahead
import StackProofs.Top.Accept.CrossedLower
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceStepLowerShown

/-! # The stack asks Link for no anycast address

Only a configuration asks Link for IPv6 addresses, and it asks for none that is anycast. So the log starts without such
a request (`sets_no_anycast_of_start`), and every call has a step that adds none (`sets_no_anycast_of_shown`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

theorem sets_no_anycast_of_start {state : p.State} {start : PublicNetStart p state} {m : PublicModel p}
    (made : p.InitialModel start m) : ∀ e ∈ m.linkLog, SetsNoAnycast e := by
  intro e there
  obtain ⟨_, rfl⟩ := made.linkStart.ticks e there
  exact nofun

/-- What one call adds to the log. -/
theorem sets_no_anycast_of_shown {before after : p.State} {call : PublicCall p before after}
    {seen : List (PublicObservation p)} (shown : call.LowerShown seen) :
    ∀ e ∈ PublicObservation.linkSteps seen, SetsNoAnycast e := by
  intro e there
  cases call with
  | poll | pollEgress | pollIngressSingle | pollMaintenance => exact (shown.choose_spec.linkNormal e there).quiet.2.2
  | setIpAddrs => exact (shown.2.1 e there).2.2
  | setHardwareAddr =>
    rcases shown.2 with none_ | ⟨_, _, -, -, one⟩
    · rw [none_] at there; cases there
    · rw [one] at there; obtain rfl := List.mem_singleton.mp there; exact nofun
  | learnNeighbour4 =>
    have learned := shown.2
    unfold LearnShown at learned
    split at learned
    · rw [learned] at there; cases there
    · obtain ⟨_, -, ⟨-, is⟩ | ⟨-, is⟩⟩ := learned <;> rw [is] at there <;> simp at there
      · obtain ⟨_, -, rfl⟩ := there; exact nofun
      · rcases there with ⟨_, -, rfl⟩ | rfl <;> exact nofun
  | _ => rw [shown.1] at there; cases there

/-- Link's own calls for an address are not made by the stack, so no request at all asks for an anycast one. -/
theorem no_anycast_of_reached {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (sets : ∀ e ∈ m.linkLog, SetsNoAnycast e) : NoAnycast m.linkLog := by
  obtain ⟨_, -, held⟩ := reached.link_log_held
  have setters := bySetters_of_kept (configured_kept held) (noAddressCall_of_linked reached.crossed.lower.linked)
  intro e there
  cases e with
  | normal own => cases own <;> first | rfl | exact absurd (setters _ there) (by simp [_root_.Link.Calls.Ev.asks])
  | directRequest6 _ asked _ _ =>
    cases asked with
    | withdraw => rfl
    | install _ anycast _ _ =>
      cases anycast with
      | false => rfl
      | true => exact absurd rfl (sets _ there _ _ _ _ _ _)
  | _ => rfl

#print axioms sets_no_anycast_of_start
#print axioms sets_no_anycast_of_shown
#print axioms no_anycast_of_reached

end StackAcceptJoin
