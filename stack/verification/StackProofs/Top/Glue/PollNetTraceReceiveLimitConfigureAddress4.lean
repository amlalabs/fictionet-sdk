import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressArp

/-! An IPv4 address taken or withdrawn: the same under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.withdraw4` with the receive limit zero in what it returns. -/
def withdraw4N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (address : U32) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.withdraw4 mem self address >>= fun r => ok (withLimit 0#usize r)

/-- `Link.withdraw4` does not read the receive limit and returns the one it got. -/
theorem withdraw4_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (address : U32) :
    Link.withdraw4 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address = (withdraw4N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address >>= fun r => ok (withLimit d r)) := by
  unfold withdraw4N
  limit_free [Link.withdraw4, Link.place4, nextArp_limit]

/-- `Link.address4` with the receive limit zero in what it returns. -/
def address4N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (request : fictionet_interface_packets.Address4Request) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.address4 mem self request >>= fun r => ok (withLimit 0#usize r)

/-- `Link.address4` does not read the receive limit and returns the one it got. -/
theorem address4_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (request : fictionet_interface_packets.Address4Request) :
    Link.address4 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request = (address4N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request >>= fun r => ok (withLimit d r)) := by
  unfold address4N
  limit_free [Link.address4, Link.ours, nextArp_limit, withdraw4_limit]

theorem address4_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (request : fictionet_interface_packets.Address4Request) :
    KeptBy withLimit (fun s => Link.address4 mem s request) := by
  exact keptBy_of_free (call := fun s => Link.address4 mem s request) (callN := fun s => address4N mem s request)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact address4_limit ..)

end ReceiveLimit

/-- The same call on the comparison Link returns the comparison of the actual Link,
which keeps its limit. -/
theorem unboundedReceive_address4 {before after : ArrayLink} {request : fictionet_interface_packets.Address4Request}
    (run : Link.address4 Mem before request = ok after) :
    Link.address4 Mem (unboundedReceive before) request = ok (unboundedReceive after) ∧
      after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.address4_kept Mem request run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.address4_kept
#print axioms unboundedReceive_address4

end StackGlue.Poll
