import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase

/-! A frame held back by the device is noted in the same way under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.deferred` with the receive limit zero in what it returns. -/
def deferredN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred mem self now >>= fun r => ok (withLimit 0#usize r)

/-- `Link.deferred` does not read the receive limit and returns the one it got. -/
theorem deferred_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now = (deferredN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now >>= fun r => ok (withLimit d r)) := by
  unfold deferredN
  limit_free [Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred, Link.advance]

theorem deferred_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    KeptBy withLimit (fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred mem s now) := by
  exact keptBy_of_free (call := fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred mem s now) (callN := fun s => deferredN mem s now)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact deferred_limit ..)

end ReceiveLimit

/-- `deferred` on the comparison Link leaves the same Link: its clock and its three
times of holding back. The returned Link keeps the actual limit. -/
theorem unboundedReceive_deferred {before after : ArrayLink} {now : U64}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Mem before now = ok after) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Mem (unboundedReceive before) now =
      ok (unboundedReceive after) ∧ after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.deferred_kept Mem now run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.deferred_kept
#print axioms unboundedReceive_deferred

end StackGlue.Poll
