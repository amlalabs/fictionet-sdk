import StackProofs.Top.Accept.SettingsTold
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.TextSincePolls
import StackProofs.Top.Glue.PollNetTraceSawTexts

/-! # Every call keeps since when text waits after the program's polls

Text that waited through a call counts its wait as before (`PublicCall.Saw.texts`), so what `TextSincePolls` says of the
polls before the call stays (`TextSincePolls.follows`). A poll that sends adds itself to them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {g : Program}

/-- What is said of the polls before a call holds after it. -/
theorem TextSincePolls.follows (texts : TextSincePolls before m g) (reached : PublicReached p before m)
    (there : PublicReached p after next) (saw : call.Saw m next seen) (follows : m.Follows seen next) :
    TextSincePolls after next g := by
  intro t past polled
  obtain ⟨since, log, waits⟩ := texts t past polled
  have stood := saw.texts reached
  have rel := reached.tcp.1
  have rel' := there.tcp.1
  rw [PublicTextStood, log] at stood
  rw [follows.base, follows.tcpLog, log] at rel'
  rw [log] at rel
  refine ⟨since ++ PublicObservation.tcpSteps seen, by rw [follows.tcpLog, log, List.append_assoc], fun nm waited => ?_⟩
  rw [follows.base] at waited ⊢
  obtain ⟨first, second⟩ := waited.split rel (by simpa only [List.append_assoc] using rel')
  exact stood.now rel' (waits nm first) second

#print axioms TextSincePolls.follows

end StackAccept
