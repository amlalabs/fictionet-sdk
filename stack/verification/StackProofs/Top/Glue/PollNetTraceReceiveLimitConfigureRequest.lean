import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import FictionetLayerLink.Groups.nd_needs_dad
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureRequestCalls
import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersNotices
import FictionetLayerLink.Groups.discovery_Link_install
import FictionetLayerLink.Groups.discovery_Link_request

/-! An IPv6 address installed or withdrawn: the same under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `discovery.Link.install` with the receive limit zero in what it returns. -/
def installN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128) (anycast : Bool) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.install mem self now address anycast >>= fun r => ok (withLimit 0#usize r)

/-- `discovery.Link.install` does not read the receive limit and returns the one it got. -/
theorem install_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (address : U128) (anycast : Bool) :
    discovery.Link.install mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address anycast = (installN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address anycast >>= fun r => ok (withLimit d r)) := by
  unfold installN
  limit_free [discovery.Link.install, Link.ipv6_disabled, dropOwedNa_limit, withdrawOwn_limit, schedule_limit, newOwn_limit, oweUp_limit]

/-- `discovery.Link.request` with the receive limit zero in what it returns. -/
def requestN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (request : fictionet_interface_packets.AddressRequest) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.request mem self now request >>= fun r => ok (withLimit 0#usize r)

/-- `discovery.Link.request` does not read the receive limit and returns the one it got. -/
theorem request_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (request : fictionet_interface_packets.AddressRequest) :
    discovery.Link.request mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request = (requestN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request >>= fun r => ok (withLimit d r)) := by
  unfold requestN
  limit_free [discovery.Link.request, install_limit, withdraw_limit]

theorem request_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (request : fictionet_interface_packets.AddressRequest) :
    KeptBy withLimit (fun s => discovery.Link.request mem s now request) := by
  exact keptBy_of_free (call := fun s => discovery.Link.request mem s now request) (callN := fun s => requestN mem s now request)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact request_limit ..)

end ReceiveLimit

/-- The same call on the comparison Link returns the comparison of the actual Link,
which keeps its limit. -/
theorem unboundedReceive_request {before after : ArrayLink} {now : U64} {request : fictionet_interface_packets.AddressRequest}
    (run : discovery.Link.request Mem before now request = ok after) :
    discovery.Link.request Mem (unboundedReceive before) now request = ok (unboundedReceive after) ∧
      after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.request_kept Mem now request run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.request_kept
#print axioms unboundedReceive_request

end StackGlue.Poll
