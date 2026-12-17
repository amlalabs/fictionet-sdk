import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressArp
import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersRun
import StackProofs.Top.Glue.PollNetTraceReceiveLimitRouterAdvertisedCalls

/-! The link hands up the same record under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.pull` with the receive limit zero in what it returns. -/
def pullN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result (fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8)) × Link M A N O N6 R6 D6 Ow OU) :=
  Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull mem self now >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.pull` does not read the receive limit and returns the one it got. -/
theorem pull_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now = (pullN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now >>= fun r => ok (limitSnd d r)) := by
  unfold pullN
  limit_free_lite [Bool.false_eq_true, Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull, Link.pull_owed, Link.advance, timers_limit,
    Link.fail_due_arp, failDueArpLoop_limit, upCapacity_limit, oweParameters_limit]

theorem pull_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    KeptBy limitSnd (fun s => Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull mem s now) := by
  exact keptBy_of_free (call := fun s => Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull mem s now) (callN := fun s => pullN mem s now)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact pull_limit ..)

end ReceiveLimit

/-- `pull` on the comparison Link hands up the same record, or nothing, and leaves
the same Link: its timers, the ARP requests failed, the record taken off the
queue and the router parameters owed after it. The returned Link keeps the
actual limit. -/
theorem unboundedReceive_pull {before after : ArrayLink} {now : U64} {answer : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (run : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem before now = ok (answer, after)) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem (unboundedReceive before) now =
      ok (answer, unboundedReceive after) ∧ after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.pull_kept Mem now run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.2.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.pull_kept
#print axioms unboundedReceive_pull

end StackGlue.Poll
