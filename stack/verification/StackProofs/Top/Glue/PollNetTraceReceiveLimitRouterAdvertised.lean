import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimers
import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersApply
import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersDue
import StackProofs.Top.Glue.PollNetTraceReceiveLimitRouterAdvertisedCalls

/-! A Router Advertisement is taken in the same way under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `discovery.Link.router_advertised` with the receive limit zero in what it returns. -/
def routerAdvertisedN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (envelope : ndwire.Envelope) (read : ndwire.Read) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.router_advertised mem self now envelope read >>= fun r => ok (withLimit 0#usize r)

/-- `discovery.Link.router_advertised` does not read the receive limit and returns the one it got. -/
theorem routerAdvertised_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (envelope : ndwire.Envelope) (read : ndwire.Read) :
    discovery.Link.router_advertised mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now envelope read = (routerAdvertisedN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now envelope read >>= fun r => ok (withLimit d r)) := by
  unfold routerAdvertisedN
  obtain ⟨header, slla, tlla, mtu, nonce⟩ := read
  cases header <;> limit_free_lite [Bool.false_eq_true, discovery.Link.router_advertised, apply6_limit, routerLifetime_limit,
    oweParameters_limit, refreshDeadlines_limit, nextDue_limit]

theorem router_advertised_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (envelope : ndwire.Envelope) (read : ndwire.Read) :
    Kept (fun s => discovery.Link.router_advertised mem s now envelope read) :=
  kept_of_free (call := fun s => discovery.Link.router_advertised mem s now envelope read) (callN := fun s => routerAdvertisedN mem s now envelope read)
    (by rintro ⟨⟩ limit; exact routerAdvertised_limit ..)

end ReceiveLimit

/-- The Link's work on a Router Advertisement runs the same on the comparison
Link, whatever the message says. The returned Link keeps the actual limit. -/
theorem unboundedReceive_router_advertised {before after : ArrayLink} {now : U64} {envelope : ndwire.Envelope} {read : ndwire.Read}
    (run : discovery.Link.router_advertised Mem before now envelope read = ok after) :
    discovery.Link.router_advertised Mem (unboundedReceive before) now envelope read =
      ok (unboundedReceive after) ∧ after.receive_limit = before.receive_limit :=
  (ReceiveLimit.router_advertised_kept Mem now envelope read run).imp_left (· core.num.Usize.MAX)

#print axioms ReceiveLimit.routerAdvertised_limit
#print axioms ReceiveLimit.router_advertised_kept
#print axioms unboundedReceive_router_advertised

end StackGlue.Poll
