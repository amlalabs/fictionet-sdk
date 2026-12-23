import LinkLayer.Effect.Discovery.OweParameters

/-! # `discovery.Link.routers_changed`: the router list has a new generation

IP is owed a report when the default router is no longer the one it was told of. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `s` with `count` more generations of its router list. -/
abbrev newGeneration (s : Link M A N O N6 R6 D6 Ow OU) (count : U64) : Link M A N O N6 R6 D6 Ow OU :=
  { s with nd := { s.nd with generation := core.num.U64.wrapping_add s.nd.generation count } }

/-- `RoutersChanged mem s count s'`: `routers_changed` on `s` leaves `s'`. -/
inductive RoutersChanged (s : Link M A N O N6 R6 D6 Ow OU) (count : U64) : Link M A N O N6 R6 D6 Ow OU → Prop
  /-- IP was told of the default router already. -/
  | same (chosen : nd.Nd.default_router mem (newGeneration s count).nd = ok s.nd.router_told) :
      RoutersChanged s count (newGeneration s count)
  /-- It was not: a report is owed. -/
  | moved {router : U128} {s' : Link M A N O N6 R6 D6 Ow OU}
      (chosen : nd.Nd.default_router mem (newGeneration s count).nd = ok router)
      (other : router ≠ s.nd.router_told)
      (told : OweParameters mem (newGeneration s count) s') : RoutersChanged s count s'

theorem routers_changed_effect (s : Link M A N O N6 R6 D6 Ow OU) (count : U64)
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.routers_changed mem s count = ok s' ↔ RoutersChanged mem s count s' := by
  unfold discovery.Link.routers_changed
  simp only [lift, Std.bind_ok]
  constructor
  · intro run
    obtain ⟨router, chosen, run⟩ := Library.bind_ok_inv run
    by_cases other : router = s.nd.router_told
    · rw [ite_eq_right (by simp [other])] at run
      obtain rfl := Library.ok_inj run
      exact .same (other ▸ chosen)
    · rw [ite_eq_left (by simp [other])] at run
      exact .moved chosen other ((owe_parameters_effect mem _ _).mp run)
  · intro effect
    cases effect with
    | same chosen => rw [chosen, Std.bind_ok, ite_eq_right (by simp)]
    | moved chosen other told =>
      rw [chosen, Std.bind_ok, ite_eq_left (by simp [other])]
      exact (owe_parameters_effect mem _ _).mpr told

/-- Only the generation, the router told and the upward queue change. -/
theorem routers_changed_frame {s s' : Link M A N O N6 R6 D6 Ow OU} {count : U64}
    (run : discovery.Link.routers_changed mem s count = ok s') :
    s' = { s with
      nd := { s.nd with
        generation := core.num.U64.wrapping_add s.nd.generation count
        router_told := s'.nd.router_told }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } := by
  cases (routers_changed_effect mem s count s').mp run with
  | same => rfl
  | moved _ _ told => exact owe_parameters_frame mem ((owe_parameters_effect mem _ _).mpr told)

theorem routers_changed_keeps_parts {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) {s s' : Link M A N O N6 R6 D6 Ow OU} {count : U64}
    (run : discovery.Link.routers_changed mem s count = ok s') :
    LinkRecord.Keeps [.ndGeneration, .ndRouterTold, .owedUp, .owedUpLen] s s' := by
  frame_same [routers_changed_frame mem run]

end LinkEffect

namespace LinkMarkFree

/-- `discovery.Link.routers_changed` with the deferral mark cleared on what it returns. -/
def routersChangedN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (count : U64) :
    Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.routers_changed mem self count >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.routers_changed` is mark-free. -/
theorem routersChanged_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (count : U64) :
    discovery.Link.routers_changed mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) count =
      (routersChangedN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) count >>= fun r => ok (withMark d r)) := by
  unfold routersChangedN
  mark_free [discovery.Link.routers_changed, oweParameters_mark]

/-- Router changes preserve the deferral mark, including when they queue
new parameters for the upper layer. -/
theorem routers_changed_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU)
    (d : When) (count : U64) :
    discovery.Link.routers_changed mem (withMark d self) count =
      (discovery.Link.routers_changed mem (withMark .Never self) count >>= fun r => ok (withMark d r)) := by
  cases self
  mark_free [discovery.Link.routers_changed, oweParameters_mark]

end LinkMarkFree
