import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressWrapCalls

/-! The link writes the same header before a packet under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.wrap` with the receive limit zero in what it returns. -/
def wrapN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (request : fictionet_interface_packets.Frame U32) (out : Slice U8) : Result (Link M A N O N6 R6 D6 Ow OU × Slice U8) :=
  Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem self now request out >>= fun r => ok (limitFst 0#usize r)

/-- `Link.wrap` does not read the receive limit and returns the one it got. -/
theorem wrap_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (request : fictionet_interface_packets.Frame U32) (out : Slice U8) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request out = (wrapN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request out >>= fun r => ok (limitFst d r)) := by
  unfold wrapN
  limit_free [limitFst, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap, destinationForSend_limit, wrapResolved_limit]

theorem wrap_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (request : fictionet_interface_packets.Frame U32) (out : Slice U8) :
    KeptBy limitFst (fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now request out) := by
  exact keptBy_of_free (call := fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now request out) (callN := fun s => wrapN mem s now request out)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact wrap_limit ..)

end ReceiveLimit

/-- `wrap` on the comparison Link writes the same octets and leaves the same Link:
the neighbour used, the destination noted, a neighbour probed. The returned Link
keeps the actual limit. -/
theorem unboundedReceive_wrap {before after : ArrayLink} {now : U64} {request : fictionet_interface_packets.Frame U32} {out : Slice U8} {written : Slice U8}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem before now request out = ok (after, written)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem (unboundedReceive before) now request out =
      ok (unboundedReceive after, written) ∧ after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.wrap_kept Mem now request out run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.1.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.wrap_kept
#print axioms unboundedReceive_wrap

end StackGlue.Poll
