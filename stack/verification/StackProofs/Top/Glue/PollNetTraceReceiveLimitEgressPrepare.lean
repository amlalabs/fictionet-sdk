import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressReady
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressArp
import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersRun
import LinkLayer.Effect.ReceiveLimit.TimersDue

/-! The link asks for the same frame, or none, under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.prepare` with the receive limit zero in what it returns. -/
def prepareN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result (Option (fictionet_core.layer.Header fictionet_interface_frames.Device) × Link M A N O N6 R6 D6 Ow OU) :=
  Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem self now >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.prepare` does not read the receive limit and returns the one it got. -/
theorem prepare_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now = (prepareN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now >>= fun r => ok (limitSnd d r)) := by
  unfold prepareN
  limit_free_lite [Bool.false_eq_true, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare, Link.advance, timers_limit, pruneOwed_limit,
    ndReadyLen_limit, LinkReceiveLimit.nextDue_limit, Link.deferred_now, Link.owed_len_of, requestHeader_limit]

theorem prepare_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    KeptBy limitSnd (fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now) := by
  exact keptBy_of_free (call := fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now) (callN := fun s => prepareN mem s now)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact prepare_limit ..)

end ReceiveLimit

/-- `prepare` on the comparison Link gives the same header, or none, and the same
Link: its timers, the frames pruned, a frame held back, an ARP request failed.
The returned Link keeps the actual limit. -/
theorem unboundedReceive_prepare {before after : ArrayLink} {now : U64} {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem before now = ok (header, after)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem (unboundedReceive before) now =
      ok (header, unboundedReceive after) ∧ after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.prepare_kept Mem now run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.2.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.prepare_kept
#print axioms unboundedReceive_prepare

end StackGlue.Poll
