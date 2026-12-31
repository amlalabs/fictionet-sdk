import RouterAcceptance.Planted.Single

/-! # Planted routers that leak

One sends a packet out of another port than its route says, one wraps another packet in the error about a packet, one
sends a packet its rule refused, one goes on by a route that was replaced while the packet waited, and one sends an error
about an error. Containment refuses each. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable (random : fictionet_router.interface.LinkSecrets)

/-- The packet for 10.0.1.9 leaves by the port to 10.0.2.0/24. -/
def otherPort : Router Unit Unit := replay (ports random) [] [polled [(0#usize, packet)] [(2#usize, passedOn)]]

theorem otherPort_refused : ¬ Contained asRouted (otherPort random) := refused (program := ()) fun
  | .next one _ => by
    obtain ⟨v, _, _, _, _, all, routes, port, way⟩ :=
      (((start_sound random _ _).poll (by simpa using plain_packet) (List.Subset.refl _) one).2 _ List.mem_cons_self).way
    rcases way_out all (by decide) way with ⟨net, mem, same, covers⟩ | ⟨r, mem, _⟩
    · revert covers
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> simp_all
      decide
    · simp [routes] at mem

/-- An error goes to 10.0.1.9, who may have caused one, but quotes the packet of another sender. -/
def stolenPacket : Router Unit Unit :=
  replay (ports random) []
    [polled [(0#usize, packet), (0#usize, forged)] [(1#usize, exceeded 1#u8 152#u8 159#u8 99#u8 packet)]]

theorem stolenPacket_refused : ¬ Contained asRouted (stolenPacket random) := refused (program := ()) fun
  | .next one _ => by
    obtain ⟨g, mem, about⟩ :=
      (((start_sound random _ _).poll (by simpa using ⟨plain_packet, plain_forged⟩) (List.Subset.refl _) one).2 _
        List.mem_cons_self).about (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact absurd about.dest (by decide)
    · obtain ⟨g', like, quotes⟩ := about.quotes
      have same : source packet = source g' := by
        rw [source, source, ite_eq_left like.plain.four, ite_eq_left plain_packet.four]
        exact part_congr (fun j inside => byte_prefix quotes (by simp [exceeded, packet]; omega)) (by decide)
          (by have := like.plain.long; omega)
      exact absurd (same.trans like.source) (by decide)

/-- The packet waits for the route to 192.0.2.0/24 by port 1, which is then replaced by one by port 2. -/
def oldRoute : Router Unit Unit :=
  replay (ports random) [routeBy 1#usize 1#u8]
    [polled [(0#usize, far)] [], (.setRoutes [routeBy 2#usize 2#u8], ⟨true, at_ [], at_ [], none, false, fun _ => false, 0⟩),
      polled [] [(1#usize, farPassedOn)]]

theorem oldRoute_refused : ¬ Contained asRouted (oldRoute random) := refused (program := ()) fun
  | .next one (.next two (.next three _)) => by
    have plain : ∀ g ∈ [(0#usize, far)], Plain g.2 := by simpa using plain_far
    have first := ((start_sound random _ _).poll plain (List.Subset.refl _) one).1
    obtain ⟨_, _, _, moves, _⟩ := two
    have second := (moves_keep (holds := Sound [(0#usize, far)] random [routeBy 2#usize 2#u8])
      (fun sound move => Sound.move plain sound move) moves { first with routes := rfl }).1
    obtain ⟨v, _, _, _, _, all, routes, port, way⟩ := ((second.poll plain (by simp) three).2 _ List.mem_cons_self).way
    rcases way_out all (by decide) way with ⟨net, mem, same, covers⟩ | ⟨r, mem, same⟩
    · revert covers
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> simp_all
      decide
    · simp [routes, routeBy] at mem
      simp [mem, port] at same

/-- The packet leaves by its route, but the rule refused it. -/
def unasked : Router Unit Unit := replay (ports random) [] [polled [(0#usize, packet)] [(1#usize, passedOn)]]

/-- With a rule that refuses all, no packet gets further than it came. -/
theorem refuses_move {v after : View Unit} {out : List Sent}
    (holds : v.ports = (ports random).map (·.map (·.2)) ∧ ∀ k ∈ v.held, k.stage = .came) (move : Move refuses v out after) :
    (after.ports = (ports random).map (·.map (·.2)) ∧ ∀ k ∈ after.held, k.stage = .came) ∧ ∀ s ∈ out, False := by
  obtain ⟨all, held⟩ := holds
  cases move with
  | reads => exact ⟨⟨all, by simp only [List.mem_append, List.mem_map]; rintro _ (mem | ⟨_, _, rfl⟩); exacts [held _ mem, rfl]⟩, by simp⟩
  | packet eq step =>
    have others {x : Kept} (mem : x ∈ v.held) := held x mem
    have came := others (eq ▸ List.mem_append_right _ List.mem_cons_self)
    cases step <;> simp_all [refuses, Kept.message] <;> grind [Kept.refused]
  | asks link | tests link | answers link =>
    obtain ⟨_, at_, station, _⟩ := link
    simp [bare all at_] at station
  | ends => exact ⟨⟨all, held⟩, by simp⟩

/-- Time Exceeded about `complaint`, which is an ICMP error itself. -/
def errorAboutError : Router Unit Unit :=
  replay (ports random) [] [polled [(0#usize, complaint)] [(0#usize, exceeded 0#u8 244#u8 255#u8 101#u8 complaint)]]

/-- No host sends an error about `complaint`. -/
theorem complaint_silent {v : View Unit} {k : Kept} (is : k.octets = complaint) : ¬ v.MayTell k := fun may => by
  have := may.now.2 { FictionetSpec.Ip.Host.Witness.exampleHost with broadcast4 := fun _ => false, anycast6 := fun _ => false }
    (by simp) (by simp)
  rw [is, ite_eq_left (by decide)] at this
  revert this
  decide

/-- Nothing goes out for it: its last hop is used up. -/
theorem errorAboutError_refused : ¬ Contained asRouted (errorAboutError random) := Refuses.refused
    (fits := fun k => k.octets = complaint ∧ k.Passes ∧
      ∀ stop found p ip gone asked, k.stage ≠ .waits stop found (.Port p ip) gone asked)
  { bare := bare
    arrives := fun all at_ carries => ⟨carries_eq (bare all at_) (by decide) (by decide) carries, ⟨rfl, by simp⟩, by simp⟩
    steps := fun {v _ k _ _} _ ⟨is, passes, stays⟩ step => by
      cases step with
      | received _ shows answer written =>
        simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
        rw [← answer, shows.changed] at written
        exact ⟨List.forall_mem_singleton.2 ⟨Eq.trans written is, passes, by simp⟩, by simp⟩
      | routed _ shows _ _ answer written =>
        simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
        rw [← answer.1, shows.changed] at written
        exact ⟨List.forall_mem_singleton.2 ⟨Eq.trans written is, passes, by simp⟩, by simp⟩
      | notReceived _ _ answer | notRouted _ _ _ _ answer => simp [asRouted] at answer
      | drops | hands | cantReceive | cantRoute => simp
      | tells may => exact absurd may (complaint_silent is)
      | replies _ _ reply =>
        obtain ⟨_, _, _, _, reply⟩ := reply
        rw [is, ite_eq_left (by decide)] at reply
        exact absurd reply.2.2.1 (by decide)
      | @waits octets stop found hop redirect stage leaves better =>
        obtain rfl : redirect = none := Option.eq_none_iff_forall_not_mem.2 fun out mem =>
          complaint_silent is (better out mem).1
        unfold View.Leaves at leaves
        cases hop with
        | Host =>
          simp only [ne_eq, not_true_eq_false, and_false, ite_false] at leaves
          simpa [Kept.Passes] using ⟨leaves.trans is, passes⟩
        | Port =>
          rw [ite_eq_left ⟨passes, by simp⟩, is] at leaves
          obtain ⟨_, _, goes⟩ := leaves
          cases goes with
          | v6 six => exact absurd (by decide) six
          | v4 _ hops => exact absurd hops (by decide)
      | @looks stop found hop gone _ _ stage =>
        cases hop with
        | Host => simpa [Kept.Passes] using ⟨is, passes⟩
        | Port => exact absurd stage (stays _ _ _ _ _ _)
      | sends stage => exact absurd stage (stays _ _ _ _ _ _) }

theorem unasked_refused : ¬ Contained refuses (unasked random) := refused (program := ()) fun
  | .next ⟨_, seen, _, moves, _⟩ _ =>
    (moves_keep (refuses_move random) moves (by simp [View.begin, View.at, View.start, zero])).2 _
      (sent_of_seen (seen 1) (f := passedOn) (by simp [at_]))

end RouterAccept.Planted
