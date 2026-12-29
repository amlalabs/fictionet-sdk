import RouterAcceptance.Native
import FictionetRouterCounted.router_builder_Builder_build
import Library

/-! # What the calls on `Router::builder` come to

They hand what they are given to `Router::new`, in a step each. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept
open fictionet_router.Counted.router.builder

set_option autoImplicit false

namespace RouterProofs.Top

theorem put_eq {Ports Routes Slots R : Type} {ports : Ports} {slots : Slots} {listed : Routes}
    {program : R} {put : router.builder.Builder Ports Routes Slots R} {steps : Nat}
    (set : Put ports slots listed program put steps) :
    put = ⟨ports, listed, slots, program⟩ ∧ steps ≤ 1 := by
  induction set with
  | builder called =>
    obtain rfl := Library.ok_inj ((RouterPortsArrayPairUsizeRoute0SlotsTuple.builder.erase _ _ _).mpr ⟨_, called⟩)
    exact ⟨rfl, ((RouterPortsArrayPairUsizeRoute0SlotsTuple.builder.bounded _ _).run_le called).trans
      (by cost_norm; exact Nat.le_refl _)⟩
  | routes _ called ih =>
    obtain ⟨rfl, few⟩ := ih
    obtain rfl := Library.ok_inj ((BuilderPortsArrayPairUsizeRoute0SlotsR.routes.erase _ _ _).mpr ⟨_, called⟩)
    exact ⟨rfl, Nat.max_le.mpr ⟨few, ((BuilderPortsArrayPairUsizeRoute0SlotsR.routes.bounded _ _).run_le called).trans
      (by cost_norm; exact Nat.le_refl _)⟩⟩
  | rule rule _ called ih =>
    obtain ⟨rfl, few⟩ := ih
    obtain rfl := Library.ok_inj ((BuilderPortsRoutesSlotsTuple.rule.erase rule _ _ _).mpr ⟨_, called⟩)
    exact ⟨rfl, Nat.max_le.mpr ⟨few, ((BuilderPortsRoutesSlotsTuple.rule.bounded rule _ _).run_le called).trans
      (by cost_norm; exact Nat.le_refl _)⟩⟩

variable {D R Ports Routes Slots : Type} {MTU : Usize} {driver : fictionet_stack.device.Device D}
  {portRoom : room.Room Ports (Port (Recorded D))} {routeRoom : room.Room Routes RouteBy}
  {slotRoom : room.Room Slots (memory.Slot MTU)} {portsIn : Ports → List (Port (Recorded D))}
  {routesIn : Routes → List RouteBy} {slots : Slots} {rule : rules.Rule R} {held : Ports} {listed : Routes}
  {program : R} {result : Answer (router.Router Ports Routes Slots R)}

theorem new_of_built {put : router.builder.Builder Ports Routes Slots R} {asked more : Nat}
    (set : Put held slots listed program put asked)
    (called : (Counted.router.builder.Builder.build portRoom routeRoom slotRoom rule (recording driver) put).run =
      ok (result, more)) :
    router.Router.new portRoom routeRoom slotRoom rule (recording driver) held listed program slots = ok result := by
  obtain ⟨rfl, _⟩ := put_eq set
  exact (Builder.build.erase portRoom routeRoom slotRoom rule (recording driver) _ _).mpr ⟨_, called⟩

theorem made_of_new {ports : List (NewPort D)} {steps : Nat}
    (made : PortsMade driver ports (some (portsIn held)) steps)
    (new : router.Router.new portRoom routeRoom slotRoom rule (recording driver) held listed program slots =
      ok result) :
    ∃ taken, MadeSo driver portRoom routeRoom slotRoom portsIn routesIn slots rule ports (routesIn listed) program
      (match result with | .Ok router => some router | .Err _ => none) taken := by
  obtain ⟨_, started⟩ := (RouterPortsArrayPairUsizeRoute0SlotsTuple.builder.erase held slots _).mp rfl
  obtain ⟨_, routed⟩ := (BuilderPortsArrayPairUsizeRoute0SlotsR.routes.erase _ listed _).mp rfl
  obtain ⟨_, ruled⟩ := (BuilderPortsRoutesSlotsTuple.rule.erase rule _ program _).mp rfl
  obtain ⟨_, built⟩ := (Builder.build.erase portRoom routeRoom slotRoom rule (recording driver)
    ⟨held, listed, slots, program⟩ result).mp new
  have all := MadeSo.new (routesIn := routesIn) made rfl (.rule rule (.routes (.builder started) routed) ruled) built
  cases result <;> exact ⟨_, all⟩

end RouterProofs.Top
