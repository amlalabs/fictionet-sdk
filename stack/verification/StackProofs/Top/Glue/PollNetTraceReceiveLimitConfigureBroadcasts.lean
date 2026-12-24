import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import FictionetLayerLink.Groups.Link_set_ipv4_broadcasts_loop0
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressArp

/-! The IPv4 broadcasts set, with the neighbours they clear: the same under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll
namespace ReceiveLimit

/-- `Link.set_ipv4_broadcasts_loop1`, which clears the neighbours at a broadcast, with the
receive limit zero in its arguments. -/
def broadcastsLoopN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (y0 : Medium) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : nd.Nd M A N O N6 R6 D6 Ow OU) (y16 : Ow) (y17 : Usize) (y18 : Usize) (y19 : OU) (y20 : Usize) (y21 : Usize) (y22 : Usize) (y23 : U64) (y24 : U64) (y25 : U64) (y26 : When) (y27 : When) (y28 : When) (slot : Usize) : Result (Row M A N O N6 R6 D6 Ow OU) :=
  Link.set_ipv4_broadcasts_loop1 mem y0 0#usize y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 slot

theorem broadcastsLoop_limit_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) :
    ∀ (k : Nat) (slot : Usize) (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : nd.Nd M A N O N6 R6 D6 Ow OU) (y16 : Ow) (y17 : Usize) (y18 : Usize) (y19 : OU) (y20 : Usize) (y21 : Usize) (y22 : Usize) (y23 : U64) (y24 : U64) (y25 : U64) (y26 : When) (y27 : When) (y28 : When), Usize.max - slot.val ≤ k →
      Link.set_ipv4_broadcasts_loop1 mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 slot = (broadcastsLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 slot >>= fun r => ok (limitRow y1 r)) := by
  intro k
  induction k with
  | zero =>
    intro slot y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 hm
    conv_lhs => rw [Link.set_ipv4_broadcasts_loop1]
    conv_rhs => rw [broadcastsLoopN, Link.set_ipv4_broadcasts_loop1]
    have hno : ¬ (slot < y10) := fun hi => by scalar_tac
    limit_free [hno]
  | succ k ih =>
    intro slot y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 hm
    conv_lhs => rw [Link.set_ipv4_broadcasts_loop1]
    conv_rhs => rw [broadcastsLoopN, Link.set_ipv4_broadcasts_loop1]
    by_cases hlt : slot < y10
    · obtain ⟨next, step, after⟩ := Library.ok_of_spec (Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
      have rest : ∀ (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : nd.Nd M A N O N6 R6 D6 Ow OU) (y16 : Ow) (y17 : Usize) (y18 : Usize) (y19 : OU) (y20 : Usize) (y21 : Usize) (y22 : Usize) (y23 : U64) (y24 : U64) (y25 : U64) (y26 : When) (y27 : When) (y28 : When), Link.set_ipv4_broadcasts_loop1 mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 next = (broadcastsLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 next >>= fun r => ok (limitRow y1 r)) :=
        fun y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 => ih next y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 (by scalar_tac)
      limit_free [Link.broadcast_hop4, Link.broadcast4, Link.forget_neighbour_hint, hlt, step, rest, limitRow]
    · limit_free [hlt]

/-- `Link.set_ipv4_broadcasts_loop1` does not read the receive limit and returns the one it got. -/
theorem broadcastsLoop_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : nd.Nd M A N O N6 R6 D6 Ow OU) (y16 : Ow) (y17 : Usize) (y18 : Usize) (y19 : OU) (y20 : Usize) (y21 : Usize) (y22 : Usize) (y23 : U64) (y24 : U64) (y25 : U64) (y26 : When) (y27 : When) (y28 : When) (slot : Usize) :
    Link.set_ipv4_broadcasts_loop1 mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 slot = (broadcastsLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 slot >>= fun r => ok (limitRow y1 r)) :=
  broadcastsLoop_limit_meas mem _ slot y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 (le_refl _)

/-- `Link.trim_neighbours` with the receive limit zero in what it returns. -/
def trimNeighboursN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.trim_neighbours mem self >>= fun r => ok (withLimit 0#usize r)

/-- `Link.trim_neighbours` does not read the receive limit and returns the one it got. -/
theorem trimNeighbours_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) :
    Link.trim_neighbours mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) = (trimNeighboursN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) >>= fun r => ok (withLimit d r)) := by
  unfold trimNeighboursN
  limit_free [Link.trim_neighbours]

/-- `Link.set_ipv4_broadcasts` with the receive limit zero in what it returns. -/
def setBroadcastsN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.set_ipv4_broadcasts mem self broadcasts >>= fun r => ok (withLimit 0#usize r)

/-- `Link.set_ipv4_broadcasts` does not read the receive limit and returns the one it got. -/
theorem setBroadcasts_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (broadcasts : Slice U32) :
    Link.set_ipv4_broadcasts mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) broadcasts = (setBroadcastsN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) broadcasts >>= fun r => ok (withLimit d r)) := by
  unfold setBroadcastsN
  limit_free [Link.set_ipv4_broadcasts, broadcastsLoop_limit, trimNeighbours_limit, nextArp_limit]

theorem set_ipv4_broadcasts_kept {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32) :
    KeptBy withLimit (fun s => Link.set_ipv4_broadcasts mem s broadcasts) := by
  exact keptBy_of_free (call := fun s => Link.set_ipv4_broadcasts mem s broadcasts) (callN := fun s => setBroadcastsN mem s broadcasts)
    (by intros; rfl) (by intros; rfl) (by rintro ⟨⟩ limit; exact setBroadcasts_limit ..)

end ReceiveLimit

/-- The same call on the comparison Link returns the comparison of the actual Link,
which keeps its limit. -/
theorem unboundedReceive_set_ipv4_broadcasts {before after : ArrayLink} {broadcasts : Slice U32}
    (run : Link.set_ipv4_broadcasts Mem before broadcasts = ok after) :
    Link.set_ipv4_broadcasts Mem (unboundedReceive before) broadcasts = ok (unboundedReceive after) ∧
      after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := ReceiveLimit.set_ipv4_broadcasts_kept Mem broadcasts run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.receive_limit) kept).symm⟩

#print axioms ReceiveLimit.set_ipv4_broadcasts_kept
#print axioms unboundedReceive_set_ipv4_broadcasts

end StackGlue.Poll
