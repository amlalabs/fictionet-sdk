import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase

/-! The link names the same running resolution under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.resolving_v6` with the receive limit zero in what it returns. -/
def resolvingV6N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (request : fictionet_interface_packets.Frame U32) : Result (Option U64 × Link M A N O N6 R6 D6 Ow OU) :=
  Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 mem self request >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.resolving_v6` does not read the receive limit and returns the one it got. -/
theorem resolvingV6_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (request : fictionet_interface_packets.Frame U32) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request = (resolvingV6N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request >>= fun r => ok (limitSnd d r)) := by
  unfold resolvingV6N
  limit_free [Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6, Link.resolving6]

theorem resolving_v6_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (request : fictionet_interface_packets.Frame U32) :
    KeptBy limitSnd (fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 mem s request) := by
  exact keptBy_of_free (call := fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 mem s request) (callN := fun s => resolvingV6N mem s request)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact resolvingV6_limit ..)

end ReceiveLimit

/-- `resolving_v6` on the comparison Link gives the same token, or none, and leaves
the same Link. -/
theorem unboundedReceive_resolving_v6 {before after : ArrayLink} {request : fictionet_interface_packets.Frame U32} {token : Option U64}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem before request = ok (token, after)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem (unboundedReceive before) request =
      ok (token, unboundedReceive after) ∧ after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.resolving_v6_kept Mem request run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.2.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.resolving_v6_kept
#print axioms unboundedReceive_resolving_v6

end StackGlue.Poll
