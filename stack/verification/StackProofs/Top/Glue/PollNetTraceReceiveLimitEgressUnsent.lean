import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressUnsentCalls

/-! A frame that did not go is dropped in the same way under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.unsent` with the receive limit zero in what it returns. -/
def unsentN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (why : fictionet_interface_datagrams.SendRefusal) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent mem self now why >>= fun r => ok (withLimit 0#usize r)

/-- `Link.unsent` does not read the receive limit and returns the one it got. -/
theorem unsent_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (why : fictionet_interface_datagrams.SendRefusal) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now why = (unsentN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now why >>= fun r => ok (withLimit d r)) := by
  unfold unsentN
  limit_free [Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent, Link.advance, readyDad_limit, dadRefused_limit, dropUnsent_limit]

theorem unsent_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (why : fictionet_interface_datagrams.SendRefusal) :
    KeptBy withLimit (fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent mem s now why) := by
  exact keptBy_of_free (call := fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent mem s now why) (callN := fun s => unsentN mem s now why)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact unsent_limit ..)

end ReceiveLimit

/-- `unsent` on the comparison Link leaves the same Link: an address test tried
again, or the frame dropped. The returned Link keeps the actual limit. -/
theorem unboundedReceive_unsent {before after : ArrayLink} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem before now why = ok after) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem (unboundedReceive before) now why =
      ok (unboundedReceive after) ∧ after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.unsent_kept Mem now why run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.unsent_kept
#print axioms unboundedReceive_unsent

end StackGlue.Poll
