import LinkLayer.Effect.ReceiveLimit.Receive
import LinkLayer.Effect.ReceiveLimit.EgressBase
import LinkLayer.Effect.ReceiveLimit.EgressHeaderCalls

/-! The link answers a packet in the same way under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace LinkReceiveLimit

open LinkLayerTop (limited)
unseal limited

variable {lm : _root_.Link.Calls.LinkMemory}
/-- `Link.header` with the receive limit zero in what it returns. -/
def headerN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (request : fictionet_interface_packets.Frame U32) : Result (fictionet_core.layer.Sending fictionet_interface_frames.Device fictionet_interface_datagrams.SendRefusal × Link M A N O N6 R6 D6 Ow OU) :=
  Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem self request >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.header` does not read the receive limit and returns the one it got. -/
theorem header_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (request : fictionet_interface_packets.Frame U32) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request = (headerN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request >>= fun r => ok (limitSnd d r)) := by
  unfold headerN
  limit_free [Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header, prepareHeader_limit]

/-- `Link.send_to` with the receive limit zero in what it returns. -/
def sendToN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (request : fictionet_interface_packets.Frame U32) : Result (SendTo × Link M A N O N6 R6 D6 Ow OU) :=
  Link.send_to mem self request >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.send_to` does not read the receive limit and returns the one it got. -/
theorem sendTo_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (request : fictionet_interface_packets.Frame U32) :
    Link.send_to mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request = (sendToN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request >>= fun r => ok (limitSnd d r)) := by
  unfold sendToN
  limit_free [Link.send_to, prepareHeader_limit]

theorem header_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (request : fictionet_interface_packets.Frame U32) :
    KeptBy limitSnd (fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s request) := by
  exact keptBy_of_free (call := fun s => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s request) (callN := fun s => headerN mem s request)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact header_limit ..)

/-- `header` on the comparison Link gives the same answer: the header's length, later,
or the refusal. The returned Link is the same and keeps the actual limit. -/
theorem unlimited_header {before after : lm.State} {request : fictionet_interface_packets.Frame U32} {answer : fictionet_core.layer.Sending fictionet_interface_frames.Device fictionet_interface_datagrams.SendRefusal}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem before request = ok (answer, after)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem (limited core.num.Usize.MAX before) request =
      ok (answer, limited core.num.Usize.MAX after) ∧ after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := header_kept lm.mem request run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.2.receive_limit) kept).symm⟩

end LinkReceiveLimit
