import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureStack

/-! # The staged clock laws of a link with no receive limit

A configuration keeps the limit, and so does the link read at its caller's clock. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The laws of `Rel` are laws of `Rel` with no receive limit. -/
def LinkStagedClockLaws.unlimited {im : IpMemory} {E : Type} {Rel : lm.State → List E → List PollLinkEv → Prop}
    (laws : LinkStagedClockLaws lm im Rel)
    (target : ∀ link t, (laws.atTarget link t).receive_limit = link.receive_limit) :
    LinkStagedClockLaws lm im (Unlimited Rel) where
  Stage link t g h := laws.Stage link t g h ∧ link.receive_limit = core.num.Usize.MAX
  atTarget := laws.atTarget
  of_rel rel := ⟨laws.of_rel rel.1, rel.2⟩
  to_rel stage at_ := ⟨laws.to_rel stage.1 at_, stage.2⟩
  at_target stage := ⟨laws.at_target stage.1, (target _ _).trans stage.2⟩
  clock_le stage := laws.clock_le stage.1
  atTarget_clock stage := laws.atTarget_clock stage.1
  atTarget_fields stage := laws.atTarget_fields stage.1
  atTarget_rows stage := laws.atTarget_rows stage.1
  configure_batch stage early behind run :=
    let ⟨t₁, more, le, after⟩ := laws.configure_batch stage.1 early behind run
    ⟨t₁, more, le, after, (stack_configure_unlimited run).2.trans stage.2⟩
  arrive_bridge below stage := laws.arrive_bridge below stage.1
  pull_bridge stage := laws.pull_bridge stage.1
  prepare_bridge stage := laws.prepare_bridge stage.1
  advance_bridge stage := laws.advance_bridge stage.1
  prepare_lower_bridge stage := laws.prepare_lower_bridge stage.1

end StackGlue.Poll
