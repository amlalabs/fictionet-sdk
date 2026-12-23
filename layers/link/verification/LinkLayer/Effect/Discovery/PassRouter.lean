import LinkLayer.Effect.Discovery.RoutersChanged

/-! # `discovery.Link.pass_router`: the next router on the list is preferred -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `PassRouter mem s router s'`: `pass_router` on `s` leaves `s'`. -/
inductive PassRouter (s : Link M A N O N6 R6 D6 Ow OU) (router : U128) : Link M A N O N6 R6 D6 Ow OU → Prop
  /-- `router` is not on the list. -/
  | absent {count place : Usize} (size : nd.Nd.routers_len mem s.nd = ok count)
      (placed : discovery.Link.router_place mem s router = ok place)
      (absent : router = 0#u128 ∨ count.val ≤ place.val) : PassRouter s router s
  /-- The place after `router`'s, or the first after the last, is looked at first from now on. -/
  | passed {count place next : Usize} {s' : Link M A N O N6 R6 D6 Ow OU}
      (size : nd.Nd.routers_len mem s.nd = ok count)
      (placed : discovery.Link.router_place mem s router = ok place)
      (some : router ≠ 0#u128) (listed : place.val < count.val)
      (after : next.val = if place.val + 1 = count.val then 0 else place.val + 1)
      (changed : RoutersChanged mem { s with nd := { s.nd with router_next := next } } 1#u64 s') :
      PassRouter s router s'

theorem pass_router_effect (s : Link M A N O N6 R6 D6 Ow OU) (router : U128)
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.pass_router mem s router = ok s' ↔ PassRouter mem s router s' := by
  unfold discovery.Link.pass_router
  have one : (1#usize).val = 1 := rfl
  constructor
  · intro run
    obtain ⟨count, size, run⟩ := Library.bind_ok_inv run
    obtain ⟨place, placed, run⟩ := Library.bind_ok_inv run
    by_cases skip : router = 0#u128 ∨ count.val ≤ place.val
    · rw [ite_eq_left (by simpa using skip)] at run
      obtain rfl := Library.ok_inj run
      exact .absent size placed skip
    · rw [ite_eq_right (by simpa using skip)] at run
      obtain ⟨some, listed⟩ := not_or.mp skip
      obtain ⟨sum, add, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, wrap, run⟩ := Library.bind_ok_inv run
      have sumVal := Library.add_val add
      refine .passed size placed some (Nat.lt_of_not_le listed) ?_
        ((routers_changed_effect mem _ _ _).mp run)
      by_cases last : sum = count
      · rw [ite_eq_left last] at wrap
        rw [← Library.ok_inj wrap, ite_eq_left (by rw [← last]; omega)]
        rfl
      · rw [ite_eq_right last] at wrap
        have other : sum.val ≠ count.val := fun same => last (UScalar.eq_of_val_eq same)
        rw [← Library.ok_inj wrap, ite_eq_right (by omega)]
        omega
  · intro effect
    cases effect with
    | absent size placed absent =>
      rw [size, Std.bind_ok, placed, Std.bind_ok, ite_eq_left (by simpa using absent)]
    | @passed count place next _ size placed some listed after changed =>
      obtain ⟨sum, add, sumVal⟩ :=
        Library.usize_add_ok place 1#usize (by have := count.hBounds; scalar_tac)
      have wrap : (if sum = count then ok 0#usize else ok sum : Result Usize) = ok next := by
        by_cases last : sum = count
        · rw [ite_eq_left (by rw [← last]; omega)] at after
          rw [ite_eq_left last, UScalar.eq_of_val_eq (show (0#usize).val = next.val from after.symm)]
        · have other : sum.val ≠ count.val := fun same => last (UScalar.eq_of_val_eq same)
          rw [ite_eq_right (by omega)] at after
          rw [ite_eq_right last, UScalar.eq_of_val_eq (show sum.val = next.val by omega)]
      rw [size, Std.bind_ok, placed, Std.bind_ok,
        ite_eq_right (by simpa using not_or.mpr ⟨some, Nat.not_le.mpr listed⟩), add, Std.bind_ok, wrap,
        Std.bind_ok]
      exact (routers_changed_effect mem _ _ _).mpr changed

theorem pass_router_keeps_parts {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) {s s' : Link M A N O N6 R6 D6 Ow OU} {router : U128}
    (run : discovery.Link.pass_router mem s router = ok s') :
    LinkRecord.Keeps [.ndRouterNext, .ndGeneration, .ndRouterTold, .owedUp, .owedUpLen] s s' := by
  cases (pass_router_effect mem s router s').mp run with
  | absent => exact .refl _ _
  | passed _ _ _ _ _ changed =>
    frame_same [routers_changed_frame mem ((routers_changed_effect mem _ _ _).mpr changed)]

end LinkEffect

namespace LinkMarkFree

/-- `discovery.Link.pass_router` with the deferral mark cleared on what it returns. -/
def passRouterN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (router : U128) :
    Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.pass_router mem self router >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.pass_router` is mark-free. -/
theorem passRouter_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (router : U128) :
    discovery.Link.pass_router mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) router =
      (passRouterN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) router >>= fun r => ok (withMark d r)) := by
  unfold passRouterN
  mark_free [discovery.Link.pass_router, discovery.Link.router_place, routersChanged_mark]

end LinkMarkFree
