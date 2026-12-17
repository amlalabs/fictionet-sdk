import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase

/-! Releasing a frame changes no link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.Insts.Fictionet_coreLayerHoldsTuple.release` with the receive limit zero in what it returns. -/
def releaseN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (refused : Option Unit) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.Insts.Fictionet_coreLayerHoldsTuple.release mem self now refused >>= fun r => ok (withLimit 0#usize r)

/-- `Link.Insts.Fictionet_coreLayerHoldsTuple.release` does not read the receive limit and returns the one it got. -/
theorem release_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (refused : Option Unit) :
    Link.Insts.Fictionet_coreLayerHoldsTuple.release mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now refused = (releaseN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now refused >>= fun r => ok (withLimit d r)) := by
  unfold releaseN
  limit_free [Link.Insts.Fictionet_coreLayerHoldsTuple.release]

theorem release_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (refused : Option Unit) :
    KeptBy withLimit (fun s => Link.Insts.Fictionet_coreLayerHoldsTuple.release mem s now refused) := by
  exact keptBy_of_free (call := fun s => Link.Insts.Fictionet_coreLayerHoldsTuple.release mem s now refused) (callN := fun s => releaseN mem s now refused)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact release_limit ..)

end ReceiveLimit

/-- `release` on the comparison Link leaves the same Link. -/
theorem unboundedReceive_release {before after : ArrayLink} {now : U64} {refused : Option Unit}
    (run : Link.Insts.Fictionet_coreLayerHoldsTuple.release Mem before now refused = ok after) :
    Link.Insts.Fictionet_coreLayerHoldsTuple.release Mem (unboundedReceive before) now refused =
      ok (unboundedReceive after) ∧ after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.release_kept Mem now refused run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.release_kept
#print axioms unboundedReceive_release

end StackGlue.Poll
