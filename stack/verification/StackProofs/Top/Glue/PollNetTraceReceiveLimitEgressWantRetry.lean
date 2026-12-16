import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressWant
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressWake

/-! A wanted neighbour and when to try again: the same under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.want_retry` with the receive limit zero in what it returns. -/
def wantRetryN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (request : fictionet_interface_packets.Frame U32) : Result (Option fictionet_core.layer.Retry × Link M A N O N6 R6 D6 Ow OU) :=
  Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry mem self now request >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.want_retry` does not read the receive limit and returns the one it got. -/
theorem wantRetry_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (request : fictionet_interface_packets.Frame U32) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request = (wantRetryN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request >>= fun r => ok (limitSnd d r)) := by
  unfold wantRetryN
  limit_free [Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry, want_limit, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake, Link.wake_deferred, Link.deferred_now]

theorem want_retry_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (request : fictionet_interface_packets.Frame U32) :
    KeptBy limitSnd (fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry mem s now request) := by
  exact keptBy_of_free (call := fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry mem s now request) (callN := fun s => wantRetryN mem s now request)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact wantRetry_limit ..)

end ReceiveLimit

/-- `want_retry` on the comparison Link gives the same time to try again and leaves
the same Link. The returned Link keeps the actual limit. -/
theorem unboundedReceive_want_retry {before after : ArrayLink} {now : U64} {request : fictionet_interface_packets.Frame U32} {retry : Option fictionet_core.layer.Retry}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry Mem before now request = ok (retry, after)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry Mem (unboundedReceive before) now request =
      ok (retry, unboundedReceive after) ∧ after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.want_retry_kept Mem now request run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.2.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.want_retry_kept
#print axioms unboundedReceive_want_retry

end StackGlue.Poll
