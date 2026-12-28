import RouterAcceptance
import RouterAcceptance.Given

/-! # Non-empty witness for `RouterAccept.router_answers`

Instantiates `RouterAccept.router_answers` on all five premises at once using
the public array and `Vec` containers, the no-op rule, and the wire device,
with one port (`10.0.0.1/24`), one route (`10.0.1.0/24` via `10.0.0.2`), and
two 1500-octet packet slots. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top.WitnessAnswers

/-- Bare-IP link capabilities of 1500 octets. -/
def facts : fictionet_stack.device.DeviceCapabilities := ⟨.Ip, 1500#usize, false⟩

/-- Fixed link secrets for the witness port. -/
def secrets : LinkSecrets :=
  ⟨Array.repeat 32#usize 0#u8, Array.repeat 32#usize 0#u8⟩

/-- An IPv4 address from its four octets. -/
def ipv4 (a b c d : U8) : fictionet_core.addresses.Address :=
  .V4 (Array.make 4#usize [a, b, c, d])

/-- One bare-IP port holding `10.0.0.1/24`. -/
def portSet : PortSet :=
  ⟨facts, .Ip, secrets, [⟨ipv4 10#u8 0#u8 0#u8 1#u8, 24#u8⟩]⟩

/-- One port table entry. -/
def ports : List (NewPort (Option (Slice U8))) := [some (none, portSet)]

/-- One route to `10.0.1.0/24` via `10.0.0.2` on port `0`. -/
def routes : List RouteBy :=
  [(0#usize, ⟨⟨ipv4 10#u8 0#u8 1#u8 0#u8, 24#u8⟩, ipv4 10#u8 0#u8 0#u8 2#u8, none, none⟩)]

/-- An empty 1500-octet packet slot. -/
def emptySlot : memory.Slot 1500#usize :=
  ⟨Array.repeat 1500#usize 0#u8, 0#usize, .Host, ⟨0#i64⟩, false,
    ⟨false, ipv4 0#u8 0#u8 0#u8 0#u8, .Host, .Host, 0#usize, false⟩, 0#usize⟩

/-- Two 1500-octet packet slots in a fixed array. -/
def slots : Array (memory.Slot 1500#usize) 2#usize := Array.repeat 2#usize emptySlot

/-- The concrete witness router: one array port, a `Vec` of routes, two array slots. -/
abbrev witnessRouter : Router (Option (Slice U8)) Unit :=
  native (wire facts)
    (Array.Insts.Fictionet_routerRoomRoom (Port (Recorded (Option (Slice U8)))) 1#usize)
    (alloc.vec.Vec.Insts.Fictionet_routerRoomRoom RouteBy)
    (Array.Insts.Fictionet_routerRoomRoom (memory.Slot 1500#usize) 2#usize)
    (·.val) (·.val) slots Tuple.Insts.Fictionet_routerRulesRule

/-- All five premises of `router_answers` met simultaneously on the witness router. -/
theorem witness_answers :
    Answers witnessRouter (stepsOf slots.val.length 1500) (roundsOf slots.val.length) :=
  RouterAccept.router_answers slots
    (wire_works facts) no_rule_replies
    (array_keeps (Port (Recorded (Option (Slice U8)))) 1#usize)
    (vec_keeps RouteBy)
    (array_keeps (memory.Slot 1500#usize) 2#usize)

/-- The concrete non-empty tables (1 port, 1 route) fit the witness router. -/
theorem witness_fits : witnessRouter.Fits ports routes := by
  refine ⟨fun made hlen => ?_, ?_, ?_⟩
  · exact ⟨Array.from made (by rw [hlen]; rfl), Array.from_val _ _⟩
  · exact ⟨alloc.vec.Vec.from routes (by simp only [routes, List.length_cons, List.length_nil]; scalar_tac),
      alloc.vec.Vec.from_val _ _⟩
  · intro port hmem
    simp only [ports, List.mem_singleton] at hmem
    subst hmem
    exact ⟨rfl, (by simp only [CanBe, portSet, List.length_cons, List.length_nil]; scalar_tac)⟩

/-- Non-emptiness check: one port, one route, two slots, and `Router::new` returns. -/
theorem witness_makes_nonempty :
    ports.length = 1 ∧ routes.length = 1 ∧ slots.val.length = 2 ∧
      ∃ made steps, witnessRouter.Made ports routes () made steps ∧
        steps ≤ stepsOf slots.val.length 1500 ⟨1, 1, 1⟩ := by
  have hsmall : Small ⟨1, 1, 1⟩ ports routes := by
    refine ⟨le_rfl, le_rfl, ?_⟩
    intro port hmem
    simp only [ports, List.mem_singleton] at hmem
    subst hmem
    exact le_rfl
  obtain ⟨⟨made, taken, hmade⟩, hbound⟩ := witness_answers.makes witness_fits ()
  exact ⟨rfl, rfl, slots.property, made, taken, hmade, hbound made taken ⟨1, 1, 1⟩ hmade hsmall⟩

end RouterProofs.Top.WitnessAnswers
