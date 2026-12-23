import LinkLayer.Effect.Discovery.RoutersChanged
import LinkLayer.Effect.Nd.DropRouter

/-! # `discovery.Link.remove_router`: a router leaves the list, with the next hops through it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `RemoveRouter mem s router s'`: `remove_router` on `s` leaves `s'`. -/
inductive RemoveRouter (s : Link M A N O N6 R6 D6 Ow OU) (router : U128) : Link M A N O N6 R6 D6 Ow OU → Prop
  /-- Address zero names no router. -/
  | none (zero : router = 0#u128) : RemoveRouter s router s
  /-- The loop clears its `removed` places; its next hops go, and the list has changed. -/
  | removed {rows rows' : Slice nd.Router6} {back : Slice nd.Router6 → R6} {removed : U64}
      {n : nd.Nd M A N O N6 R6 D6 Ow OU} {s' : Link M A N O N6 R6 D6 Ow OU}
      (some : router ≠ 0#u128)
      (read : mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut s.nd.routers = ok (rows, back))
      (clear : discovery.Link.remove_router_loop router rows 0#u64 0#usize = ok (rows', removed))
      (dropped : nd.Nd.drop_router mem { s.nd with routers := back rows' } router = ok n)
      (changed : RoutersChanged mem { s with nd := n } removed s') : RemoveRouter s router s'

theorem remove_router_effect (s : Link M A N O N6 R6 D6 Ow OU) (router : U128)
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.remove_router mem s router = ok s' ↔ RemoveRouter mem s router s' := by
  unfold discovery.Link.remove_router
  constructor
  · intro run
    by_cases zero : router = 0#u128
    · rw [ite_eq_left zero] at run
      obtain rfl := Library.ok_inj run
      exact .none zero
    · rw [ite_eq_right zero] at run
      obtain ⟨⟨rows, back⟩, read, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨⟨rows', removed⟩, clear, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨n, dropped, run⟩ := Library.bind_ok_inv run
      exact .removed zero read clear dropped ((routers_changed_effect mem _ _ _).mp run)
  · intro effect
    cases effect with
    | none zero => rw [ite_eq_left zero]
    | removed some read clear dropped changed =>
      rw [ite_eq_right some, read, Std.bind_ok, Std.uncurry_apply_pair, clear, Std.bind_ok,
        Std.uncurry_apply_pair]
      dsimp only at dropped ⊢
      rw [dropped, Std.bind_ok]
      exact (routers_changed_effect mem _ _ _).mpr changed

theorem remove_router_keeps_parts {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) {s s' : Link M A N O N6 R6 D6 Ow OU} {router : U128}
    (run : discovery.Link.remove_router mem s router = ok s') :
    LinkRecord.Keeps [.ndRouters, .ndDests, .ndGeneration, .ndRouterTold, .owedUp, .owedUpLen] s s' := by
  cases (remove_router_effect mem s router s').mp run with
  | none => exact .refl _ _
  | removed _ _ _ dropped changed =>
    have list := routers_changed_frame mem ((routers_changed_effect mem _ _ _).mpr changed)
    rw [drop_router_frame mem dropped] at list
    frame_same [list]

end LinkEffect

namespace LinkMarkFree

/-- `discovery.Link.remove_router` with the deferral mark cleared on what it returns. -/
def removeRouterN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (router : U128) :
    Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.remove_router mem self router >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.remove_router` is mark-free. -/
theorem removeRouter_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (router : U128) :
    discovery.Link.remove_router mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) router =
      (removeRouterN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) router >>= fun r => ok (withMark d r)) := by
  unfold removeRouterN
  mark_free [discovery.Link.remove_router, routersChanged_mark]

end LinkMarkFree
