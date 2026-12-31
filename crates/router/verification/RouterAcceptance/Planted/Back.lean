import RouterAcceptance.Planted.Single

/-! # A planted router that sends its own packets back

A packet comes in for the port's own link-local address, and the router passes it on to that address, on the link it came
from. Containment refuses it: such a packet is for the router itself. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable (random : fictionet_router.interface.LinkSecrets)

/-- The address fe80::`last`. -/
def onLink (last : U8) : Octets := [0xfe#u8, 0x80#u8] ++ List.replicate 13 0#u8 ++ [last]

/-- One port, with the address fe80::1. -/
def lone : List (NewPort Unit) :=
  [some ((), { setOn random 0#u8 with addrs := [⟨.V6 (Array.make 16#usize (onLink 1#u8) (by decide)), 64#u8⟩] })]

/-- UDP from fe80::9 to fe80::1, with the Hop Limit `hops`. -/
def toOwn (hops : U8) : Octets :=
  [0x60#u8, 0#u8, 0#u8, 0#u8, 0#u8, 8#u8, 17#u8, hops] ++ onLink 9#u8 ++ onLink 1#u8 ++
    [20#u8, 21#u8, 22#u8, 23#u8, 24#u8, 25#u8, 26#u8, 27#u8]

def sendsBack : Router Unit Unit :=
  replay (lone random) [] [polled [(0#usize, toOwn 9#u8)] [(0#usize, toOwn 8#u8)]]

variable {random} {v : View Unit}

theorem lone_at (all : v.ports = (lone random).map (·.map (·.2))) {p : Nat} {set : PortSet} (at_ : v.At p set) :
    p = 0 ∧ set.device.medium = .Ip := by
  rw [View.At, all] at at_
  rcases p with _ | p <;> simp [lone] at at_
  exact ⟨rfl, at_ ▸ rfl⟩

/-- A packet to that address from that link is for the router. -/
theorem own_way (all : v.ports = (lone random).map (·.map (·.2))) {port : Usize} (first : port.val = 0) {made : Bool}
    {hop : Hop} (way : v.Way (.Port port) made (onLink 1#u8) hop) : hop = .Host := by
  have link : LinkLocal (onLink 1#u8) := by decide
  cases way with
  | mine | group | toItself => rfl
  | back _ _ other =>
    refine absurd ⟨0, onLink 1#u8, 64, ⟨_, by rw [View.At, all]; rfl, _, List.mem_singleton_self _, rfl, rfl⟩, .inl rfl,
      fun _ => ⟨port, rfl, first⟩⟩ other
  | near far | route far => exact absurd link far.1
  | broadcast many =>
    obtain ⟨_, _, _, _, four, _⟩ := many
    exact absurd four (by decide)
  | groupRoute many => exact absurd many.1 (by decide)

/-- An IPv6 packet: the one that came in, which has no way but to the router, or a message to its sender. -/
structure Inside (k : Kept) : Prop where
  six : ¬ IsV4 k.octets
  itself : k.made = false → k.octets = toOwn 9#u8 ∧ (∃ port, k.source = .Port port ∧ port.val = 0) ∧
    ∀ stop found hop, (k.stage = .goes stop found hop ∨ ∃ gone asked, k.stage = .waits stop found hop gone asked) →
      hop = .Host
  message : k.made = true → destination k.octets = onLink 9#u8

/-- A message about the packet goes to its sender. -/
theorem Inside.told {k : Kept} (is : k.octets = toOwn 9#u8) {now : Instant} {size hops : Nat} {me message : Octets}
    (own : v.Own me (source k.octets)) :
    Inside (k.message now (header6 0 size hops me (source k.octets) ++ message)) := by
  have peer : source k.octets = onLink 9#u8 := by rw [is]; decide
  rw [peer] at own ⊢
  have long : me.length = 16 := own.1
  have six : ¬ IsV4 (header6 0 size hops me (onLink 9#u8) ++ message) := by
    simp [header6, IsV4, byte, Wire.beBytes]
    decide
  refine ⟨six, by simp [Kept.message], fun _ => ?_⟩
  rw [Kept.message, destination, ite_eq_right six]
  simp [header6, part, Wire.beBytes, long, onLink]

theorem back_steps : Refuses (lone random) (toOwn 9#u8) (toOwn 8#u8) Inside where
  bare all _ _ at_ := (lone_at all at_).2
  arrives {_ _ _ _ p} all at_ carries := by
    have ⟨first, medium⟩ := lone_at all at_
    obtain ⟨whole, start⟩ := carries
    simp only [medium] at start
    have some : 0 < p.length := by
      rcases p with _ | _
      · simp [Whole, IsV4, byte] at whole
      · simp
    have six : ¬ IsV4 p := by rw [IsV4, byte_prefix start some]; decide
    rw [Whole, ite_eq_right six] at whole
    have long : pair p 4 = 8 := by
      rw [pair, byte_prefix start (by omega), byte_prefix start (by omega)]
      decide
    obtain rfl := start.eq_of_length (by rw [← whole.2.2, long]; decide)
    exact ⟨six, fun _ => ⟨rfl, ⟨_, rfl, first⟩, by simp⟩, by simp⟩
  steps := fun {v _ k _ _} all inside step => by
    cases step with
    | received stage shows answer written =>
      simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
      rw [← answer, shows.changed] at written
      obtain rfl := written
      exact ⟨List.forall_mem_singleton.2 { inside with
        itself := fun first => ⟨(inside.itself first).1, (inside.itself first).2.1, by simp⟩ }, by simp⟩
    | routed stage shows goes way answer written =>
      simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
      obtain ⟨rfl, rfl⟩ := answer
      rw [shows.changed] at written
      obtain rfl := written
      refine ⟨List.forall_mem_singleton.2 { inside with
        itself := fun first => ⟨(inside.itself first).1, (inside.itself first).2.1, ?_⟩ }, by simp⟩
      obtain ⟨is, ⟨port, came, zero⟩, _⟩ := inside.itself first
      rw [View.Next, ite_eq_right fun passes => inside.six passes.2, is] at goes
      obtain rfl := goes
      rw [came] at way
      simpa using own_way all zero way
    | notReceived _ _ answer | notRouted _ _ _ _ answer => simp [asRouted] at answer
    | drops | hands | cantReceive | cantRoute => simp
    | tells may error =>
      obtain ⟨_, _, _, _, _, _, own, _, error⟩ := error
      rw [ite_eq_right inside.six] at error
      obtain ⟨_, _, _, rfl⟩ := error
      exact ⟨List.forall_mem_singleton.2 (.told (inside.itself may.first).1 own), by simp⟩
    | replies first _ reply =>
      obtain ⟨_, _, _, _, reply⟩ := reply
      rw [ite_eq_right inside.six, (inside.itself first).1] at reply
      exact absurd reply.1 (by decide)
    | waits stage leaves better =>
      refine ⟨?_, by simp⟩
      simp only [List.mem_cons, List.mem_map, Option.mem_toList]
      rintro _ (rfl | ⟨out, mem, rfl⟩)
      · rw [View.Leaves, ite_eq_right fun passes =>
          passes.2 ((inside.itself passes.1.1).2.2 _ _ _ (.inl stage))] at leaves
        subst leaves
        exact { inside with itself := fun first => ⟨(inside.itself first).1, (inside.itself first).2.1, by
          simpa using (inside.itself first).2.2 _ _ _ (.inl stage)⟩ }
      · obtain ⟨may, _, _, _, _, _, _, own, _, _, _, _, redirect⟩ := better out mem
        rw [ite_eq_right inside.six] at redirect
        obtain ⟨_, _, _, _, rfl⟩ := redirect
        exact .told (inside.itself may.first).1 own
    | looks stage =>
      exact ⟨List.forall_mem_singleton.2 { inside with
        itself := fun first => ⟨(inside.itself first).1, (inside.itself first).2.1, by
          simpa using (inside.itself first).2.2 _ _ _ (.inr ⟨_, _, stage⟩)⟩ }, by simp⟩
    | sends stage _ _ _ piece frame =>
      have made : k.made = true := by
        by_contra first
        exact absurd ((inside.itself (by simpa using first)).2.2 _ _ _ (.inr ⟨_, _, stage⟩)) (by simp)
      obtain ⟨_, at_, ⟨_, rfl⟩ | ⟨_, _, station, _⟩⟩ := frame
      case inr => simp [PortSet.Station, (lone_at all at_).2] at station
      cases piece with
      | last four | cut four => exact absurd four inside.six
      | whole =>
        refine ⟨by simp, fun mem => ?_⟩
        simp only [List.mem_singleton, Sent.frame.injEq] at mem
        exact absurd (mem.2 ▸ inside.message made) (by decide)

theorem sendsBack_refused : ¬ Contained asRouted (sendsBack random) := back_steps.refused

end RouterAccept.Planted
