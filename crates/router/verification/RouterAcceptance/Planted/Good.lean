import RouterAcceptance.Planted.Keeps

/-! # A run that containment allows

The router of the planted ones passes a packet on, and answers one whose last hop is used up with Time Exceeded. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules
open FictionetSpec.Ip.Host (mayReport4 broadcastTo4 singleHost4 destination4 source4)

set_option autoImplicit false

namespace RouterAccept.Planted

variable (random : fictionet_router.interface.LinkSecrets)

/-- A router whose links look nothing up may let `sent` go out from `v` on, and holds nothing then. -/
def May (v : View Unit) (sent : List Sent) : Prop :=
  v.lookups = [] → ∃ after, Moves asRouted v sent after ∧ after.held = [] ∧ after.lookups = []

theorem May.one {v mid : View Unit} {k : Kept} {new : List Kept} {out more : List Sent} (held : v.held = [k])
    (step : Step asRouted v k out new mid) (same : v.lookups = [] → mid.lookups = [])
    (rest : May { mid with held := new } more) : May v (out ++ more) := fun none =>
  (rest (same none)).imp fun _ ⟨moves, last⟩ => ⟨.next (.packet (before := []) (others := []) held step) (by simpa using moves), last⟩

/-- `k` as the rule sees it. -/
def shown (k : Kept) (short : k.octets.length ≤ Usize.max) : view.Packet := ⟨.from k.octets short, k.source, k.time, none⟩

theorem shows {k : Kept} (short : k.octets.length ≤ Usize.max) : Shown k (shown k short) := ⟨by simp [shown], rfl, rfl, rfl⟩

variable {random} {v : View Unit} {k : Kept}

theorem same (stage : Stage) : v.became k k.octets stage = { k with stage } := by simp [View.became]

theorem received (stage : k.stage = .came) (short : k.octets.length ≤ Usize.max) :
    Step asRouted v k [] [{ k with stage := .seen }] v := same (v := v) .seen ▸
  .received (octets := k.octets) (next := ()) stage (shows short) rfl rfl

theorem routed {stop : Octets} {hop : Hop} (stage : k.stage = .seen) (short : k.octets.length ≤ Usize.max)
    (goes : v.Next k stop) (way : v.Way k.source k.made stop hop) :
    Step asRouted v k [] [{ k with stage := .goes stop hop hop }] v := same (v := v) (.goes stop hop hop) ▸
  .routed (octets := k.octets) (next := ()) stage (shows short) goes way rfl rfl

/-- The ports of the runs, by number. -/
theorem at_number (all : v.ports = (ports random).map (·.map (·.2))) {q : Usize} {net : U8}
    (port : (q, net) = (0#usize, 0#u8) ∨ (q, net) = (1#usize, 1#u8)) : v.At q.val (setOn random net) := by
  rw [View.At, all]
  rcases port with port | port <;> cases port <;> rfl

/-- The router has the address 1 in each network. -/
theorem has (all : v.ports = (ports random).map (·.map (·.2))) {p n : Nat} {a : Octets} (own : v.Has p a n) :
    n = 24 ∧ ∃ net, a = [10#u8, 0#u8, net, 1#u8] := by
  obtain ⟨set, at_, own, mem, rfl, rfl⟩ := own
  rw [View.At, all] at at_
  rcases p with _ | _ | _ | p <;> simp [ports, portOn] at at_ <;> subst at_ <;> simp [setOn] at mem <;> subst mem <;>
    exact ⟨rfl, _, rfl⟩

/-- The machine 9 of a network is not all of it. -/
theorem not_broadcast (all : v.ports = (ports random).map (·.map (·.2))) (net : U8) :
    ¬ v.BroadcastAnywhere [10#u8, 0#u8, net, 9#u8] := by
  rintro ⟨_, _, _, own, _, _, _, many⟩
  rw [(has all own).1] at many
  simp [Wire.beNat] at many

/-- A machine on a network of the router is reached there. -/
theorem near (all : v.ports = (ports random).map (·.map (·.2))) (routes : v.routes = []) {source : Origin} {made : Bool}
    {q : Usize} {net : U8} (port : (q, net) = (0#usize, 0#u8) ∨ (q, net) = (1#usize, 1#u8)) :
    v.Way source made [10#u8, 0#u8, net, 9#u8] (.Port q (address 10#u8 0#u8 net 9#u8)) := by
  refine .near (p := q.val) (n := 24) ⟨?_, ?_, ?_⟩
    ⟨[10#u8, 0#u8, net, 1#u8], ⟨_, at_number all port, _, List.mem_cons_self, rfl, rfl⟩, ?_⟩
    (fun _ _ ⟨_, own, _⟩ => (has all own).1.le) (by simp [View.Leads, routes]) (not_broadcast all net) ⟨q, _, rfl, rfl, rfl⟩
  · rcases port with port | port <;> cases port <;> decide
  · rcases port with port | port <;> cases port <;> decide
  · rintro ⟨_, _, _, own, same | ⟨long, _⟩, _⟩
    · obtain ⟨_, _, rfl⟩ := has all own
      simp at same
    · simp at long
  · rcases port with port | port <;> cases port <;> decide

/-- A packet for such a machine goes there. -/
theorem delivers (all : v.ports = (ports random).map (·.map (·.2))) (routes : v.routes = []) {f : Octets}
    {q : Usize} {net : U8} (port : (q, net) = (0#usize, 0#u8) ∨ (q, net) = (1#usize, 1#u8)) (held : v.held = [k])
    (stage : k.stage = .came) (short : k.octets.length ≤ 100)
    (next : v.Next { k with stage := .seen } [10#u8, 0#u8, net, 9#u8])
    (leaves : ∀ stage, v.Leaves { k with stage } (.Port q (address 10#u8 0#u8 net 9#u8)) f) (fits : f.length ≤ 1500) :
    May v [.frame q.val f] := by
  have small : k.octets.length ≤ Usize.max := by scalar_tac
  refine May.one (out := []) held (received stage small) id ?_
  refine May.one (out := []) rfl (routed rfl small next (near (by exact all) (by exact routes) port)) id ?_
  refine May.one (out := []) rfl (.waits (redirect := none) rfl (leaves _) (by simp)) id ?_
  exact May.one (out := [.frame q.val f]) (more := []) rfl (.sends rfl
    (near (by exact all) (by exact routes) port) (at_number all port) rfl (.whole rfl fits)
    ⟨_, at_number all port, .inl ⟨rfl, rfl⟩⟩) (by simp +contextual [View.went]) fun none => ⟨_, .none _, rfl, none⟩

theorem next_plain {stop : Octets} (short : headerLength k.octets = 20) (goes : destination k.octets = stop) :
    v.Next k stop := by
  subst goes
  unfold View.Next
  split
  · refine ⟨[], ?_⟩
    rw [short, show part k.octets 20 (20 - 20) = [] from by simp [part]]
    exact .none _
  · rfl

variable (random)

/-- A poll that reads one packet, and does then what a router may do with it. -/
theorem allowed {p f : Octets} {q : Usize} (plain : Plain p)
    (rest : ∀ v : View Unit, v.ports = (ports random).map (·.map (·.2)) → v.routes = [] →
      v.told = [] → v.numbered = 0 → v.held = [⟨.Port 0#usize, false, zero, p, .came, False⟩] → May v [.frame q.val f]) :
    AllowsAll asRouted (View.start (ports random) [] ()) [polled [(0#usize, p)] [(q, f)]] := by
  have carries (v : View Unit) : v.Carries (setOn random 0#u8) p p := by
    refine ⟨?_, List.prefix_refl p⟩
    rw [Whole, ite_eq_left plain.four, plain.short]
    exact ⟨le_rfl, plain.long, plain.whole⟩
  let start := View.begin (.start (ports random) [] ()) (polled [(0#usize, p)] [(q, f)]).2 (.poll zero (D := Unit))
  have read := Move.reads (rule := asRouted) (packet := some p) (more := []) (v := start) (port := 0#usize) rfl
    (at_number rfl (.inl rfl)) (by simpa using carries _)
  obtain ⟨after, moves, held, lookups⟩ := rest { start with
    coming := Function.update start.coming 0 [], heard := [(0, p)], owed := [(0, p)],
    held := [⟨.Port 0#usize, false, zero, p, .came, False⟩] } rfl rfl rfl rfl rfl rfl
  refine .next ⟨[.frame q.val f], fun p => ?_, rfl, .next read moves, by simp [held], by simp [lookups]⟩ (.none after)
  by_cases same : q.val = p <;> simp [at_, framesBy, same]

theorem hopLess (w : Writer) : HopLess w packet (destination packet) passedOn := by
  rw [show passedOn = passedOn.take 20 ++ body packet from by decide]
  exact .v4 (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold Holds; decide +kernel) rfl (.none _)

/-- UDP from 10.0.0.9 to 10.0.1.9 goes on by port 1, with one hop less. -/
theorem passes : AllowsAll asRouted (View.start (ports random) [] ()) [polled [(0#usize, packet)] [(1#usize, passedOn)]] :=
  allowed random plain_packet fun v all routes _ _ held =>
    delivers all routes (net := 1#u8) (.inr rfl) held rfl (show packet.length ≤ 100 by decide)
      (next_plain plain_packet.short rfl) (fun _ => by
        unfold View.Leaves
        rw [ite_eq_left ⟨⟨rfl, by simp⟩, by simp⟩]
        exact ⟨fun link => absurd link
          (show ¬ (LinkLocal (source packet) ∨ LinkLocal (destination packet)) by unfold LinkLocal; decide), _, hopLess _⟩) (by decide)

/-- `spent` when its hop is known. -/
abbrev atHop : Kept :=
  ⟨.Port 0#usize, false, zero, spent, .goes [10#u8, 0#u8, 1#u8, 9#u8] (.Port 1#usize (address 10#u8 0#u8 1#u8 9#u8))
    (.Port 1#usize (address 10#u8 0#u8 1#u8 9#u8)), False⟩

/-- An error may go about it: it is the first, and from one machine to one machine. -/
theorem mayTell (all : v.ports = (ports random).map (·.map (·.2))) (none : v.told = []) : v.MayTell atHop := by
  refine ⟨rfl, by simp, ⟨by unfold LinkLocal; decide, fun host broadcasts _ => ?_⟩, fun times sub t w => ?_⟩
  · have one (net : U8) : host.broadcast4 (spec [10#u8, 0#u8, net, 9#u8]) = false :=
      Bool.eq_false_iff.2 fun many => not_broadcast all net (broadcasts _ many)
    rw [ite_eq_left (show IsV4 spent by decide)]
    rw [mayReport4, broadcastTo4, singleHost4, show destination4 (spec spent) = spec [10#u8, 0#u8, 1#u8, 9#u8] by decide,
      show source4 (spec spent) = spec [10#u8, 0#u8, 0#u8, 9#u8] by decide, one, one]
    decide
  · have := (List.length_filter_le (fun x => decide (t ≤ x ∧ x < t + w)) (times.map (· / 100)))
    have := sub.length_le
    simp [none] at *
    omega

theorem exceeds (all : v.ports = (ports random).map (·.map (·.2))) (numbered : v.numbered = 0) :
    v.TellsError atHop told := by
  refine ⟨[10#u8, 0#u8, 0#u8, 1#u8], 11, 0, [0#u8, 0#u8, 0#u8, 0#u8], spent, told.drop 20,
    ⟨rfl, _, _, _, at_number all (.inl rfl), _, List.mem_cons_self, rfl, rfl⟩,
    List.prefix_refl _, ?_⟩
  rw [ite_eq_left (show IsV4 spent by decide)]
  exact ⟨.outOfHops ⟨_, _, _, _, _, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, at_number all (.inr rfl), rfl, rfl⟩
      (show byte spent 8 ≤ 1 by decide), ⟨[152#u8, 159#u8], rfl, rfl, by unfold Holds; decide +kernel⟩, by decide,
    [101#u8, 251#u8], told.take 20, rfl, by unfold Holds; decide +kernel, by decide, by rw [numbered]; decide⟩

/-- UDP whose last hop is used up is answered with Time Exceeded, by the port it came in at. -/
theorem tells : AllowsAll asRouted (View.start (ports random) [] ())
    [polled [(0#usize, spent)] [(0#usize, told)]] :=
  allowed random plain_spent fun v all routes none numbered held => by
    have small : spent.length ≤ Usize.max := by have : spent.length = 28 := rfl; scalar_tac
    refine May.one (out := []) held (received rfl small) id ?_
    refine May.one (out := []) rfl (routed rfl small (next_plain plain_spent.short rfl)
      (near (by exact all) (by exact routes) (q := 1#usize) (net := 1#u8) (.inr rfl))) id ?_
    refine May.one (out := []) rfl (.tells (k := atHop) (mayTell (random := random) (by exact all) (by exact none))
      (exceeds random (by exact all) (by exact numbered))) id ?_
    exact delivers (k := ⟨.Port 0#usize, true, v.now, told, .came, False⟩) (f := told) (net := 0#u8)
      (by exact all) (by exact routes) (.inl rfl) rfl rfl (show told.length ≤ 100 by decide)
      (next_plain (show headerLength told = 20 by decide) (show destination told = _ by decide))
      (fun _ => by simp [View.Leaves, Kept.Passes]) (by decide)

end RouterAccept.Planted
