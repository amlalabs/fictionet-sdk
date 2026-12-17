import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressWrites

/-! The link writes the same frame under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.emit` with the receive limit zero in what it returns. -/
def emitN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (out : Slice U8) : Result (Link M A N O N6 R6 D6 Ow OU × Slice U8) :=
  Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit mem self now out >>= fun r => ok (limitFst 0#usize r)

/-- `Link.emit` does not read the receive limit and returns the one it got. -/
theorem emit_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (out : Slice U8) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now out = (emitN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now out >>= fun r => ok (limitFst d r)) := by
  unfold emitN
  limit_free_lite [Bool.false_eq_true, limitFst, limitMid, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit, Link.advance, Link.pop_owed,
    writeNdReady_limit, writeRequest_limit, writeArp_limit]

theorem emit_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (out : Slice U8) :
    KeptBy limitFst (fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit mem s now out) := by
  exact keptBy_of_free (call := fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit mem s now out) (callN := fun s => emitN mem s now out)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact emit_limit ..)

end ReceiveLimit

/-- `emit` on the comparison Link writes the same octets and leaves the same Link.
The returned Link keeps the actual limit. -/
theorem unboundedReceive_emit {before after : ArrayLink} {now : U64} {out : Slice U8} {written : Slice U8}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem before now out = ok (after, written)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem (unboundedReceive before) now out =
      ok (unboundedReceive after, written) ∧ after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.emit_kept Mem now out run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.1.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.emit_kept
#print axioms unboundedReceive_emit

end StackGlue.Poll
