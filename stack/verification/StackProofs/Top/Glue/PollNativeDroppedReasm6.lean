import StackProofs.Top.Glue.PollNativeGatherReason6
import StackProofs.Top.Glue.PollNativeAccounted6

/-! # An IPv6 reassembly the host drops

`v6.gather` and `v6.reassembled` drop one only for a reason of `ReasmDrop6` (`SilentStep6Evolved.dropped`,
`SilentStep6Native.dropped`), and no message is owed. The event is accounted for. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState}

/-- **The event of a reassembly the host drops is accounted for.** -/
theorem dropReasm6_accounted {k : Key} {t : U64} {address sg6 : Option U128} (past : List Nat)
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.dropReasm6 k) t address sg6) st')
    (reason : GatherReasonAt6 c₀ st (arrivalEv6 (.dropReasm6 k) t address sg6)) :
    Accounted c₀ past st (arrivalEv6 (.dropReasm6 k) t address sg6) st' := by
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.dropReasm6 k) t address sg6
  have why := reason _ event
  rw [taken] at why
  refine ⟨?_, fun _ more added f member => ?_, ?_⟩
  · simp only [StackAccept.Explained, event]
  · rw [ipNativeRoutedStep_owes_nothing step ((arrivalEv6_owedMade _ _ _ _).trans rfl) added] at member
    cases member
  · simp only [StackAccept.Arrived, event, taken, Told6]
    exact why

#print axioms dropReasm6_accounted

end StackGlue.Poll
