import LinkLayer.Effect.ReceiveLimit.EgressBase
import LinkLayer.Effect.ReceiveLimit.EgressWantCalls

/-! The ARP timer set anew: the same under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace LinkReceiveLimit

open LinkLayerTop (limited)
unseal limited

/-- `Link.rearm_arp` with the receive limit zero in what it returns. -/
def rearmArpN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.rearm_arp mem self >>= fun r => ok (limited 0#usize r)

/-- `Link.rearm_arp` does not read the receive limit and returns the one it got. -/
theorem rearmArp_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) :
    Link.rearm_arp mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) = (rearmArpN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) >>= fun r => ok (limited d r)) := by
  unfold rearmArpN
  limit_free [Link.rearm_arp, Link.ask_at, nextArp_limit, freedAt_limit]

theorem rearm_arp_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) :
    KeptBy limited (Link.rearm_arp mem) :=
  keptBy_of_free (call := Link.rearm_arp mem) (callN := rearmArpN mem)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact rearmArp_limit ..)

end LinkReceiveLimit
