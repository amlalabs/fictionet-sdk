module

public import NetworkDelivery
public import NetworkPath

@[expose] public section

/-! # The network's paths have finite loss

Spec-only, over `NetworkSpec`, with no change to its definitions.

* `FiniteLoss model`: from some moment on, the network drops nothing. Its
  four ways to lose a packet (`malformed`, `unrouted`, `full`, `condition`)
  are all counted in `State.drops`. A `Window` with effect `drop` and a
  `stop` time is finite loss by configuration; a full destination link is
  loss too, and the hypothesis covers it with no proof that links never fill.
* `portPath c model actions a b`: the network's path from port `a` to port
  `b`. It gives the packets offered at `a` whose route gives `b`, and takes
  the packets pulled at `b`.
* `port_path_counted`: the path is a hop that counts its drops in the
  network's drop count (`Path.Counted`), when the clock reaches due times,
  conditions release waiting rows, port `b` keeps being pulled, and the
  counter never fills.
* `port_path_finiteLoss`, `fair_port_path`: under `FiniteLoss`, the counter
  fills or the path has finite loss (`Path.FiniteLoss`). The second takes the
  hypotheses from `Fair` as it stands.

The path from one TCP to the other runs TCP, seam, IP, network, IP, seam,
TCP. Each place that can lose a segment counts its drops. The network's hop
is `port_path_counted`; a seam or IP is a relay (`Path.Feeds`) with its own
count; `Path.Arrives.feed` joins them with the sum of the counts, and
`Counter.stops_add` gives that the sum stops when each count stops.

`witness_finiteLoss`, `witness_given` and `witness_taken` show the
hypotheses can be met together, by a run of the spec's example world in
which a packet is given at port 0 and taken at port 1.
-/

namespace NetworkSpec

open Machines

/-- From some moment on, the network drops nothing. -/
def FiniteLoss (model : Nat → State) : Prop :=
  ∃ n₀, ∀ i, n₀ ≤ i → (model (i + 1)).drops.total = (model i).drops.total

/-- The network's drop count at each moment. -/
def dropCount (model : Nat → State) : Counter := fun n => (model n).drops.total

theorem finiteLoss_iff {model : Nat → State} : FiniteLoss model ↔ (dropCount model).Stops :=
  Iff.rfl

theorem dropCount_rises {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) : (dropCount model).Rises :=
  follows_drops f

/-- With no hold window, the release clause of `Fair` holds of every run:
no row waits. -/
theorem noHold_releases {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) (quiet : NoHold c) :
    ∀ i h, h ∈ (model i).held → h.due = none →
      ∃ bound j, i ≤ j ∧ bound ≤ (model j).now ∧
        ∀ now, bound ≤ now → condition c now h.packet.source h.target ≠ .hold := by
  intro i h m wait
  obtain ⟨d, due⟩ := (follows_good f i).due quiet m
  rw [wait] at due
  cases due

/-- The port the route of a packet's outer destination gives, if any. -/
def routeOf (c : Config) (bytes : Bytes) : Option Port :=
  (destination bytes).bind (route c.routes)

theorem routeOf_eq {c : Config} {bytes : Bytes} {target : Port} :
    routeOf c bytes = some target ↔
      ∃ a, destination bytes = some a ∧ route c.routes a = some target := by
  unfold routeOf
  cases destination bytes <;> simp

/-- The packets an action offers at port `a` whose route gives port `b`. -/
def offeredAt (c : Config) (a b : Port) : Action → List Bytes
  | .step _ source packets =>
      if source = a then packets.filter (fun bytes => routeOf c bytes == some b) else []
  | .next _ => []

/-- The packet an action pulls at port `b`, if any. -/
def pulledAt (b : Port) (s : State) : Action → List Bytes
  | .next port => if port = b then ((next s port).2.map (fun d => d.packet.bytes)).toList else []
  | .step .. => []

/-- The network's path from port `a` to port `b`. -/
def portPath (c : Config) (model : Nat → State) (actions : Nat → Action) (a b : Port) :
    Path Bytes :=
  Path.ofMoments (fun n => offeredAt c a b (actions n)) (fun n => pulledAt b (model n) (actions n))

/-- The network's path from a configured port `a` to port `b` counts its
drops in the network's drop count: every packet given is taken at `b`, or
the network counts a drop then or later. The clock reaches due times,
conditions release waiting rows, `b` keeps being pulled, and the counter
never fills. -/
theorem port_path_counted {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions)
    (clock : ∀ i h, h ∈ (model i).held → ∀ d, h.due = some d →
      ∃ j, i ≤ j ∧ d ≤ (model j).now)
    (releases : ∀ i h, h ∈ (model i).held → h.due = none →
      ∃ bound j, i ≤ j ∧ bound ≤ (model j).now ∧
        ∀ now, bound ≤ now → condition c now h.packet.source h.target ≠ .hold)
    {a b : Port} (valid : a < c.links.length)
    (pulls : ∀ start, ∃ i, start ≤ i ∧ actions i = .next b)
    (roomy : ∀ i, (model i).taken + 1 < Limit) :
    (portPath c model actions a b).Counted (dropCount model) := by
  intro i x given
  rw [portPath, Path.givenAt_ofMoments] at given
  cases act : actions i with
  | next port =>
    rw [act] at given
    simp [offeredAt] at given
  | step now source packets =>
    rw [act] at given
    by_cases sa : source = a
    · subst sa
      simp only [offeredAt] at given
      obtain ⟨mx, rx⟩ := List.mem_filter.1 given
      have rx' : routeOf c x = some b := by simpa using rx
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 mx
      have room : (model i).taken + packets.length < Limit := by
        have valid' : source < (model i).config.links.length := by
          rw [(follows_good f i).config]
          exact valid
        have step_eq : (step (model i) now source packets).1 = model (i + 1) := by
          have hs := f.2 i
          rw [act] at hs
          exact hs
        have next_room := roomy (i + 1)
        rcases step_counts (model i) now source packets valid' with all | full
        · rw [step_eq] at all
          omega
        · rw [step_eq] at full
          exact absurd next_room full
      have pulls' : ∀ target, (∃ a, destination x = some a ∧ route c.routes a = some target) →
          ∀ start, ∃ i, start ≤ i ∧ actions i = .next target := by
        intro target r
        have tb : target = b := by
          rw [← routeOf_eq, rx'] at r
          exact (Option.some.inj r).symm
        rw [tb]
        exact pulls
      rcases batch_delivered f clock releases act valid room hk pulls' with
        drop | ⟨target, p, l, il, pb, _, _, routed, out⟩
      · exact ⟨i, Nat.le_refl i, .inr drop⟩
      · have tb : target = b := by
          have r := routeOf_eq.2 routed
          rw [pb, rx'] at r
          exact (Option.some.inj r).symm
        subst tb
        rcases out with drop | ⟨actl, pulled⟩
        · exact ⟨l, by omega, .inr drop⟩
        · refine ⟨l, by omega, .inl ⟨x, rfl, ?_⟩⟩
          rw [portPath, Path.takenAt_ofMoments, actl]
          simp [pulledAt, pulled, pb]
    · simp [offeredAt, sa] at given

/-- Under finite loss the counter fills, or the network's path from a
configured port `a` to port `b` has finite loss. -/
theorem port_path_finiteLoss {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions)
    (clock : ∀ i h, h ∈ (model i).held → ∀ d, h.due = some d →
      ∃ j, i ≤ j ∧ d ≤ (model j).now)
    (releases : ∀ i h, h ∈ (model i).held → h.due = none →
      ∃ bound j, i ≤ j ∧ bound ≤ (model j).now ∧
        ∀ now, bound ≤ now → condition c now h.packet.source h.target ≠ .hold)
    {a b : Port} (valid : a < c.links.length)
    (pulls : ∀ start, ∃ i, start ≤ i ∧ actions i = .next b) (loss : FiniteLoss model) :
    (∃ i, ¬ (model i).taken + 1 < Limit) ∨ (portPath c model actions a b).FiniteLoss := by
  by_cases full : ∃ i, ¬ (model i).taken + 1 < Limit
  · exact .inl full
  · right
    have roomy : ∀ i, (model i).taken + 1 < Limit := by
      intro i
      by_cases r : (model i).taken + 1 < Limit
      · exact r
      · exact absurd ⟨i, r⟩ full
    exact Path.Counted.finiteLoss
      (port_path_counted f clock releases valid pulls roomy) loss

/-- `port_path_finiteLoss` with its hypotheses taken from `Fair`. -/
theorem fair_port_path {c : Config} {model : Nat → State} {actions : Nat → Action}
    (f : Follows c model actions) (fair : Fair model actions) {a b : Port}
    (valid : a < c.links.length) (linked : b < c.links.length) (loss : FiniteLoss model) :
    (∃ i, ¬ (model i).taken + 1 < Limit) ∨ (portPath c model actions a b).FiniteLoss := by
  obtain ⟨clock, pulls, releases⟩ := fair
  have config : (model 0).config = c := by
    rw [f.1]
    rfl
  rw [config] at pulls releases
  exact port_path_finiteLoss f clock releases valid (pulls b · linked) loss

/-! ## The hypotheses can be met

A run of the spec's example world: port 0 offers `sample`, which routes to
port 1; the clock moves to its due time; then port 1 is pulled forever. -/

def witnessActions : Nat → Action
  | 0 => .step 0 0 [sample]
  | 1 => .step 12 0 []
  | _ => .next 1

def witnessModel : Nat → State
  | 0 => initial exampleConfig
  | n + 1 => (evaluate (witnessModel n) (witnessActions n)).1

theorem witness_follows : Follows exampleConfig witnessModel witnessActions :=
  ⟨rfl, fun _ => rfl⟩

/-- After the pull at moment 2 the run stays put. -/
theorem witness_rest : ∀ n, witnessModel (n + 3) = witnessModel 3 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (evaluate (witnessModel (n + 3)) (witnessActions (n + 3))).1 = witnessModel 3
    rw [ih]
    show (evaluate (witnessModel 3) (.next 1)).1 = witnessModel 3
    decide

theorem witness_quiet : NoHold exampleConfig := by
  intro w m
  simp [exampleConfig] at m

theorem witness_held_late (n : Nat) : (witnessModel (n + 3)).held = [] := by
  rw [witness_rest]
  decide

theorem witness_roomy : ∀ i, (witnessModel i).taken + 1 < Limit := by
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n + 3 =>
    rw [witness_rest]
    decide

theorem witness_clock : ∀ i h, h ∈ (witnessModel i).held → ∀ d, h.due = some d →
    ∃ j, i ≤ j ∧ d ≤ (witnessModel j).now := by
  intro i h m d due
  have row : ∀ k, k = 1 ∨ k = 2 → (witnessModel k).held = [⟨⟨0, 0, 0, sample⟩, 1, 12, some 12⟩] := by
    intro k k12
    rcases k12 with rfl | rfl <;> decide
  have twelve : (witnessModel 2).now = 12 := by decide
  match i with
  | 0 =>
    have empty : (witnessModel 0).held = [] := rfl
    rw [empty] at m
    cases m
  | 1 =>
    rw [row 1 (.inl rfl)] at m
    simp only [List.mem_singleton] at m
    subst m
    simp only [Option.some.injEq] at due
    exact ⟨2, by omega, by subst due; rw [twelve]; exact Nat.le_refl _⟩
  | 2 =>
    rw [row 2 (.inr rfl)] at m
    simp only [List.mem_singleton] at m
    subst m
    simp only [Option.some.injEq] at due
    exact ⟨2, Nat.le_refl 2, by subst due; rw [twelve]; exact Nat.le_refl _⟩
  | n + 3 =>
    rw [witness_held_late] at m
    cases m

theorem witness_pulls : ∀ start, ∃ i, start ≤ i ∧ witnessActions i = .next 1 :=
  fun start => ⟨start + 2, by omega, rfl⟩

theorem witness_loss : FiniteLoss witnessModel := by
  refine ⟨3, fun i le => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  have e : 3 + n + 1 = (n + 1) + 3 := by omega
  rw [e, witness_rest (n + 1), Nat.add_comm 3 n, witness_rest n]

/-- The run's path from port 0 to port 1 has finite loss. -/
theorem witness_finiteLoss :
    (portPath exampleConfig witnessModel witnessActions 0 1).FiniteLoss := by
  rcases port_path_finiteLoss witness_follows witness_clock
      (noHold_releases witness_follows witness_quiet) (a := 0) (b := 1) (by decide)
      witness_pulls witness_loss with ⟨i, full⟩ | loss
  · exact absurd (witness_roomy i) full
  · exact loss

/-- The path gives a packet at moment 0. -/
theorem witness_given :
    (portPath exampleConfig witnessModel witnessActions 0 1).GivenAt 0 sample := by
  rw [portPath, Path.givenAt_ofMoments]
  decide

/-- The path takes it at moment 2. -/
theorem witness_taken :
    (portPath exampleConfig witnessModel witnessActions 0 1).TakenAt 2 sample := by
  rw [portPath, Path.takenAt_ofMoments]
  decide

#print axioms port_path_counted
#print axioms port_path_finiteLoss
#print axioms fair_port_path
#print axioms witness_finiteLoss
#print axioms witness_given
#print axioms witness_taken

end NetworkSpec
