import LinkLayer.Effect.ReceiveLimit.Timers
import LinkLayer.Effect.ReceiveLimit.TimersApply
import LinkLayer.Effect.ReceiveLimit.TimersDue
import LinkLayer.Effect.ReceiveLimit.RouterAdvertisedCalls

/-! A Router Advertisement is taken in the same way under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace LinkReceiveLimit

open LinkLayerTop (limited)
unseal limited

variable {lm : _root_.Link.Calls.LinkMemory}
/-- `discovery.Link.router_advertised` with the receive limit zero in what it returns. -/
def routerAdvertisedN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (envelope : ndwire.Envelope) (read : ndwire.Read) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.router_advertised mem self now envelope read >>= fun r => ok (limited 0#usize r)

/-- `discovery.Link.router_advertised` does not read the receive limit and returns the one it got. -/
theorem routerAdvertised_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (envelope : ndwire.Envelope) (read : ndwire.Read) :
    discovery.Link.router_advertised mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now envelope read = (routerAdvertisedN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now envelope read >>= fun r => ok (limited d r)) := by
  unfold routerAdvertisedN
  obtain ⟨header, slla, tlla, mtu, nonce⟩ := read
  cases header <;> limit_free_lite [Bool.false_eq_true, discovery.Link.router_advertised, apply6_limit, routerLifetime_limit,
    oweParameters_limit, refreshDeadlines_limit, nextDue_limit]

theorem router_advertised_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (envelope : ndwire.Envelope) (read : ndwire.Read) :
    Kept (fun s => discovery.Link.router_advertised mem s now envelope read) :=
  kept_of_free (call := fun s => discovery.Link.router_advertised mem s now envelope read) (callN := fun s => routerAdvertisedN mem s now envelope read)
    (by rintro ⟨⟩ limit; exact routerAdvertised_limit ..)

/-- The Link's work on a Router Advertisement runs the same on the comparison
Link, whatever the message says. The returned Link keeps the actual limit. -/
theorem unlimited_router_advertised {before after : lm.State} {now : U64} {envelope : ndwire.Envelope} {read : ndwire.Read}
    (run : discovery.Link.router_advertised lm.mem before now envelope read = ok after) :
    discovery.Link.router_advertised lm.mem (limited core.num.Usize.MAX before) now envelope read =
      ok (limited core.num.Usize.MAX after) ∧ after.receive_limit = before.receive_limit :=
  (router_advertised_kept lm.mem now envelope read run).imp_left (· core.num.Usize.MAX)

end LinkReceiveLimit
