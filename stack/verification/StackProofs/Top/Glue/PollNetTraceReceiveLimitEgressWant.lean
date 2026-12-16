import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressWantCalls

/-! The link asks for a neighbour in the same way under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.want` with the receive limit zero in what it returns. -/
def wantN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (request : fictionet_interface_packets.Frame U32) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want mem self now request >>= fun r => ok (withLimit 0#usize r)

/-- `Link.want` does not read the receive limit and returns the one it got. -/
theorem want_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (request : fictionet_interface_packets.Frame U32) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request = (wantN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request >>= fun r => ok (withLimit d r)) := by
  unfold wantN
  limit_free_lite [Bool.false_eq_true, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want, Link.advance, resolve4_limit, resolve6_limit]

theorem want_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (request : fictionet_interface_packets.Frame U32) :
    KeptBy withLimit (fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want mem s now request) := by
  exact keptBy_of_free (call := fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want mem s now request) (callN := fun s => wantN mem s now request)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact want_limit ..)

end ReceiveLimit

/-- `want` on the comparison Link leaves the same Link: the neighbour asked for, or
nothing on bare IP, at a full table or for a group address. The returned Link
keeps the actual limit. -/
theorem unboundedReceive_want {before after : ArrayLink} {now : U64} {request : fictionet_interface_packets.Frame U32}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem before now request = ok after) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem (unboundedReceive before) now request =
      ok (unboundedReceive after) ∧ after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.want_kept Mem now request run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.want_kept
#print axioms unboundedReceive_want

end StackGlue.Poll
