module

public import NetworkRuns
public import NetworkProgress

@[expose] public section

/-! # Meeting every obligation

Spec-only: this file imports no translation.

`RequiredRefinement` asks an implementation for sixteen things. Six are
about single calls: which byte strings are packets, creation and what it
gives, totality and the two step refinements. The other ten are facts about
the model's own runs, so an implementation that follows the model step by
step has them all. `Simulation` is exactly that: an invariant tying each
machine to a model state, kept by creation, `step` and `next`, with every
timely call answering. `RequiredRefinement.of_simulation` turns one into the
whole of `RequiredRefinement`, with no further premise.

`reference` is the model itself as an implementation, and
`reference_refines` proves every obligation for it: the obligations can be
met together. `refusing_fails` is the check the other way: an implementation
that refuses every configuration is rejected (by `creation`). `realizes`
says the obligations are about real executions: an implementation that meets
them makes every run of the model on a small configuration, so none of them
holds only because nothing ever runs.
-/

namespace NetworkSpec

/-- A state some run from the initial state reaches. -/
def Reachable (c : Config) (s : State) : Prop := ∃ history, Run c (initial c) history s

/-- An implementation that follows the model: `Inv c machine model` holds of
a created machine and the initial state, and every answered call keeps it,
with the model's own output. `Inv` is the implementation's to choose; it must
give `Represents`. Every premise here is about one call. -/
structure Simulation (i : Implementation) where
  Inv : Config → i.Machine → State → Prop
  bytes_cover : ∀ bytes : Bytes, bytes.length < 2 ^ 32 →
    ∃ packet : i.PacketBytes, i.bytes packet = bytes
  creation : ∀ c, c.Valid → c.Small → ∃ s, i.create c = some s
  created : ∀ c s, c.Valid → i.create c = some s → Inv c s (initial c)
  represents : ∀ c s model, c.Valid → Reachable c model → Inv c s model → Represents i s model
  step_answers : ∀ c s model now source packets, c.Valid → Reachable c model → Inv c s model →
    now < Limit → ∃ r, i.step s now source packets = some r
  step_follows : ∀ c s model now source packets after output, c.Valid → Reachable c model →
    Inv c s model → i.step s now source packets = some (after, output) →
    Inv c after (step model now source (packets.map i.bytes)).1 ∧
    i.stepResult output = (step model now source (packets.map i.bytes)).2.erase
  next_answers : ∀ c s model port, c.Valid → Reachable c model → Inv c s model →
    ∃ r, i.next s port = some r
  next_follows : ∀ c s model port after output, c.Valid → Reachable c model →
    Inv c s model → i.next s port = some (after, output) →
    Inv c after (next model port).1 ∧
    i.nextResult output = ((next model port).2.map Delivery.erase)

/-- The initial state is reachable. -/
theorem Reachable.initial (c : Config) : Reachable c (initial c) := ⟨[], Run.empty⟩

/-- One more action from a reachable state reaches a reachable state. -/
theorem Reachable.evaluate {c : Config} {model : State} (reach : Reachable c model)
    (a : Action) : Reachable c (evaluate model a).1 := by
  obtain ⟨history, run⟩ := reach
  exact ⟨_, Run.append (a := a) (o := (NetworkSpec.evaluate model a).2) run rfl⟩

/-- One answered call keeps the invariant along the model's own action, and
answers with the model's output. -/
theorem Simulation.call {i : Implementation} (sim : Simulation i) {c : Config} {s : i.Machine}
    {model : State} (valid : c.Valid) (reach : Reachable c model) (inv : sim.Inv c s model)
    {call : Call i} {after : i.Machine} {output : VisibleObservation}
    (invoked : invoke i s call = some (after, output)) :
    sim.Inv c after (evaluate model call.action).1 ∧
      (evaluate model call.action).2.erase = output := by
  cases call with
  | step now source packets =>
    simp only [invoke, Option.map_eq_some_iff] at invoked
    obtain ⟨r, stepped, er⟩ := invoked
    obtain ⟨inv', out⟩ := sim.step_follows c s model now source packets r.1 r.2 valid reach inv
      (by rw [stepped])
    simp only [Prod.mk.injEq] at er
    obtain ⟨e1, e2⟩ := er
    subst e1
    subst e2
    refine ⟨inv', ?_⟩
    rw [out]
    rfl
  | next port =>
    simp only [invoke, Option.map_eq_some_iff] at invoked
    obtain ⟨r, pulled, er⟩ := invoked
    obtain ⟨inv', out⟩ := sim.next_follows c s model port r.1 r.2 valid reach inv
      (by rw [pulled])
    simp only [Prod.mk.injEq] at er
    obtain ⟨e1, e2⟩ := er
    subst e1
    subst e2
    refine ⟨inv', ?_⟩
    rw [out]
    rfl

/-- The model run behind an execution, with the invariant. -/
theorem Simulation.lift {i : Implementation} (sim : Simulation i) :
    ∀ c s history, c.Valid → Execution i c s history →
      ∃ modelHistory model, Run c (initial c) modelHistory model ∧
        modelHistory.map Entry.erase = history ∧ sim.Inv c s model := by
  intro c s history valid exec
  induction exec with
  | @initial s made => exact ⟨[], initial c, Run.empty, rfl, sim.created c s valid made⟩
  | @call s history call after output exec' invoked ih =>
    obtain ⟨mh, model, run, erased, inv⟩ := ih
    obtain ⟨inv', out⟩ := sim.call valid ⟨mh, run⟩ inv invoked
    refine ⟨mh ++ [⟨model, call.action, (evaluate model call.action).2,
        (evaluate model call.action).1⟩], (evaluate model call.action).1,
      Run.append run rfl, ?_, inv'⟩
    rw [List.map_append, erased, ← out]
    rfl

theorem run_unique_from {c : Config} {start : State} {h1 : List Entry} {m1 : State}
    (r1 : Run c start h1 m1) :
    ∀ {h2 : List Entry} {m2 : State}, Run c start h2 m2 →
      h1.map Entry.erase = h2.map Entry.erase → h1 = h2 ∧ m1 = m2 := by
  induction r1 with
  | empty =>
    intro h2 m2 r2 same
    cases r2 with
    | empty => exact ⟨rfl, rfl⟩
    | append previous transition => simp at same
  | @append start hist1 before1 a1 o1 after1 previous1 t1 ih =>
    intro h2 m2 r2 same
    cases r2 with
    | empty => simp at same
    | @append _ hist2 before2 a2 o2 after2 previous2 t2 =>
      rw [List.map_append, List.map_append] at same
      obtain ⟨sh, se⟩ := List.append_inj' same rfl
      obtain ⟨rfl, rfl⟩ := ih previous2 sh
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, Entry.erase,
        VisibleEntry.mk.injEq] at se
      obtain ⟨rfl, _⟩ := se
      unfold Transition at t1 t2
      rw [t1] at t2
      simp only [Prod.mk.injEq] at t2
      obtain ⟨rfl, rfl⟩ := t2
      exact ⟨rfl, rfl⟩

/-- Two runs with the same erased history are the same run: the model is a
function of the calls. -/
theorem run_unique {c : Config} {h1 h2 : List Entry} {m1 m2 : State}
    (r1 : Run c (initial c) h1 m1) (r2 : Run c (initial c) h2 m2)
    (same : h1.map Entry.erase = h2.map Entry.erase) : h1 = h2 ∧ m1 = m2 :=
  run_unique_from r1 r2 same

/-- Whatever an erased run pulled at a port, the routes send there. -/
theorem visible_contained {c : Config} {mh : List Entry} {model : State}
    (run : Run c (initial c) mh model) : VisibleContained c (mh.map Entry.erase) := by
  intro e m bytes port act out
  obtain ⟨e', m', rfl⟩ := List.mem_map.1 m
  simp only [Entry.erase] at act out
  cases ho : e'.output with
  | stepped o => rw [ho] at out; cases out
  | pulled o =>
    rw [ho] at out
    cases o with
    | none => cases out
    | some d =>
      simp only [Observation.erase, VisibleObservation.pulled.injEq, Option.map_some,
        Option.some.injEq] at out
      obtain ⟨_, r⟩ := run_pulled run e' m' port d act ho
      rw [← out]
      exact r

/-- A visible delivery identifies an earlier accepted packet by its sending
port and occurrence. The port comes from the send call, independently of
the source address contained in the packet. -/
theorem visible_provenance {c : Config} {mh : List Entry} {model : State}
    (run : Run c (initial c) mh model) {i port : Nat} {delivery : VisibleDelivery}
    (delivered : (mh.map Entry.erase)[i]? = some ⟨.next port, .pulled (some delivery)⟩) :
    ∃ (j now index : Nat) (packets : List Bytes) (output : VisibleStep),
      j < i ∧ (mh.map Entry.erase)[j]? =
        some ⟨.step now delivery.source packets, .stepped output⟩ ∧
      output.accepted = true ∧ index + output.refused.length < packets.length ∧
      packets[index]? = some delivery.bytes ∧
      ∃ prior, mh[j]? = some prior ∧ delivery.ordinal = prior.before.taken + index := by
  rw [List.getElem?_map] at delivered
  obtain ⟨entry, atIndex, sameEntry⟩ := Option.map_eq_some_iff.mp delivered
  have action : entry.action = .next port := congrArg VisibleEntry.action sameEntry
  have result : entry.output.erase = .pulled (some delivery) :=
    congrArg VisibleEntry.output sameEntry
  cases observed : entry.output with
  | stepped o => simp [observed, Observation.erase] at result
  | pulled o =>
    cases o with
    | none => simp [observed, Observation.erase] at result
    | some d =>
      have same : d.erase = delivery := by simpa [observed, Observation.erase] using result
      subst delivery
      have atPort := (run_pulled run entry (List.mem_of_getElem? atIndex) port d action observed).1
      have attributed := run_provenance run i entry d.packet port atIndex
        ⟨action, by cases d; simp_all⟩
      obtain ⟨j, prior, earlier, inHistory, took⟩ := attributed
      obtain ⟨now, source, packets, output, index, sent, stepped, accepted, within,
        bytes, ordinal, sourceIs, _⟩ := took
      subst source
      refine ⟨j, now, index, packets, output.erase, earlier, ?_, accepted, within,
        bytes, prior, inHistory, ordinal⟩
      simp [List.getElem?_map, inHistory, Entry.erase, sent, stepped, Observation.erase, Delivery.erase, StepOutput.erase]

/-- The model's states along a sequence of actions, from the initial state. -/
def trail (c : Config) (actions : Nat → Action) : Nat → State
  | 0 => initial c
  | n + 1 => (evaluate (trail c actions n) (actions n)).1

/-- Every timely sequence of actual calls runs, from every created machine.
This constructs the implementation's infinite execution, not only its model. -/
theorem Simulation.realizes_calls {i : Implementation} (sim : Simulation i)
    (c : Config) (valid : c.Valid) (s0 : i.Machine) (made : i.create c = some s0)
    (calls : Nat → Call i) (timely : ∀ n, (calls n).Timely) :
    ∃ states : Nat → i.Machine, ∃ outputs : Nat → VisibleObservation,
      states 0 = s0 ∧
      (∀ n, invoke i (states n) (calls n) = some (states (n + 1), outputs n)) ∧
      (∀ n, Represents i (states n) (trail c (fun n => (calls n).action) n)) ∧
      (∀ n, (evaluate (trail c (fun n => (calls n).action) n) (calls n).action).2.erase = outputs n) := by
  classical
  let model := trail c (fun n => (calls n).action)
  have reach : ∀ n, Reachable c (model n) := by
    intro n
    induction n with
    | zero => exact Reachable.initial c
    | succ n ih => exact ih.evaluate _
  have answers (n : Nat) (s : { m : i.Machine // sim.Inv c m (model n) }) :
      ∃ r : i.Machine × VisibleObservation,
        invoke i s.val (calls n) = some r ∧ sim.Inv c r.1 (model (n + 1)) := by
    have answered : ∃ after output, invoke i s.val (calls n) = some (after, output) := by
      cases call : calls n with
      | step now source packets =>
        have ht : now < Limit := by simpa [call, Call.Timely] using timely n
        obtain ⟨r, hr⟩ := sim.step_answers c s.val (model n) now source packets valid (reach n) s.property ht
        exact ⟨r.1, .stepped (i.stepResult r.2), by simp [invoke, hr]⟩
      | next port =>
        obtain ⟨r, hr⟩ := sim.next_answers c s.val (model n) port valid (reach n) s.property
        exact ⟨r.1, .pulled (i.nextResult r.2), by simp [invoke, hr]⟩
    obtain ⟨after, output, invoked⟩ := answered
    exact ⟨(after, output), invoked, (sim.call valid (reach n) s.property invoked).1⟩
  let path : (n : Nat) → { m : i.Machine // sim.Inv c m (model n) } := fun n =>
    Nat.rec ⟨s0, sim.created c s0 valid made⟩
      (fun n previous => ⟨(Classical.choose (answers n previous)).1,
        (Classical.choose_spec (answers n previous)).2⟩) n
  refine ⟨fun n => (path n).val, fun n => (Classical.choose (answers n (path n))).2,
    rfl, ?_, ?_, ?_⟩
  · intro n
    exact (Classical.choose_spec (answers n (path n))).1
  · intro n
    exact sim.represents c _ _ valid (reach n) (path n).property
  · intro n
    exact (sim.call valid (reach n) (path n).property
      (Classical.choose_spec (answers n (path n))).1).2

/-- An implementation that follows the model meets every obligation. -/
theorem RequiredRefinement.of_simulation {i : Implementation} (sim : Simulation i) :
    RequiredRefinement i := by
  -- The model run behind an execution, standing for the machine.
  have lifted : ∀ c s history, c.Valid → Execution i c s history →
      ∃ mh model, Run c (initial c) mh model ∧ mh.map Entry.erase = history ∧
        sim.Inv c s model ∧ Represents i s model := by
    intro c s history valid exec
    obtain ⟨mh, model, run, erased, inv⟩ := sim.lift c s history valid exec
    exact ⟨mh, model, run, erased, inv, sim.represents c s model valid ⟨mh, run⟩ inv⟩
  -- A model the caller matched is that same model.
  have matched : ∀ c s history model, c.Valid → Execution i c s history →
      Matches i c s history model → Reachable c model ∧ sim.Inv c s model := by
    intro c s history model valid exec ⟨mh0, run0, erased0, _⟩
    obtain ⟨mh, model', run, erased, inv, _⟩ := lifted c s history valid exec
    obtain ⟨_, same⟩ := run_unique run0 run (erased0.trans erased.symm)
    rw [same]
    exact ⟨⟨mh, run⟩, inv⟩
  exact {
    bytes_cover := sim.bytes_cover
    initialization := fun c s valid made =>
      sim.represents c s (initial c) valid (Reachable.initial c) (sim.created c s valid made)
    creation := sim.creation
    totality := by
      intro c s history call valid exec timely
      obtain ⟨mh, model, run, _, inv, _⟩ := lifted c s history valid exec
      cases call with
      | step now source packets =>
        obtain ⟨r, e⟩ := sim.step_answers c s model now source packets valid ⟨mh, run⟩ inv timely
        exact ⟨r.1, .stepped (i.stepResult r.2), by simp [invoke, e]⟩
      | next port =>
        obtain ⟨r, e⟩ := sim.next_answers c s model port valid ⟨mh, run⟩ inv
        exact ⟨r.1, .pulled (i.nextResult r.2), by simp [invoke, e]⟩
    step_refines := by
      intro c s history model now source packets after output valid exec given stepped
      obtain ⟨reach, inv⟩ := matched c s history model valid exec given
      obtain ⟨inv', out⟩ :=
        sim.step_follows c s model now source packets after output valid reach inv stepped
      exact ⟨sim.represents c after _ valid
        (reach.evaluate (.step now source (packets.map i.bytes))) inv', out⟩
    next_refines := by
      intro c s history model port after output valid exec given pulled
      obtain ⟨reach, inv⟩ := matched c s history model valid exec given
      obtain ⟨inv', out⟩ := sim.next_follows c s model port after output valid reach inv pulled
      exact ⟨sim.represents c after _ valid (reach.evaluate (.next port)) inv', out⟩
    trace_lift := by
      intro c s history valid exec
      obtain ⟨mh, model, run, erased, _, rep⟩ := lifted c s history valid exec
      exact ⟨model, mh, run, erased, rep⟩
    routes_fixed := by
      intro c s history valid exec
      obtain ⟨mh, model, run, erased, _, rep⟩ := lifted c s history valid exec
      have fixed := run_routes_fixed run
      refine ⟨?_, mh, model, run, erased, rep, fixed⟩
      rw [← fixed.1]
      exact rep.1
    counted := by
      intro c s history valid exec
      obtain ⟨mh, model, run, _, _, rep⟩ := lifted c s history valid exec
      obtain ⟨_, _, held, taken, delivered, drops⟩ := rep
      have := run_counted run
      unfold Accounted at this
      rw [taken, delivered, drops, held.length_eq, List.length_map]
      exact this
    capacity := by
      intro c s history valid exec
      obtain ⟨mh, model, run, erased, _, rep⟩ := lifted c s history valid exec
      exact ⟨mh, model, run, erased, rep, run_bounded run⟩
    occurrences := by
      intro c s history valid exec
      obtain ⟨mh, model, run, erased, _, rep⟩ := lifted c s history valid exec
      exact ⟨mh, model, run, erased, rep, run_ordered run⟩
    provenance := by
      intro c s history valid exec
      obtain ⟨mh, model, run, erased, _, rep⟩ := lifted c s history valid exec
      exact ⟨mh, model, run, erased, rep, run_provenance run⟩
    containment := by
      intro c s history valid exec
      obtain ⟨mh, model, run, erased, _, _⟩ := lifted c s history valid exec
      rw [← erased]
      exact visible_contained run
    single_disposition := by
      intro c s history valid exec
      obtain ⟨mh, model, run, erased, _, rep⟩ := lifted c s history valid exec
      exact ⟨mh, model, run, erased, rep, run_single run⟩
    no_gateway := by
      intro c s history valid exec none e m bytes port gw act out
      obtain ⟨mh, model, run, erased, _, _⟩ := lifted c s history valid exec
      rw [← erased] at m
      exact none bytes.bytes port gw (visible_contained run e m bytes port act out)
    progress := by
      intro c states calls outputs valid made invoked
      have along : ∀ n, Reachable c (trail c (fun n => (calls n).action) n) ∧
          sim.Inv c (states n) (trail c (fun n => (calls n).action) n) := by
        intro n
        induction n with
        | zero => exact ⟨Reachable.initial c, sim.created c _ valid made⟩
        | succ n ih => exact ⟨ih.1.evaluate _, (sim.call valid ih.1 ih.2 (invoked n)).1⟩
      exact ⟨trail c (fun n => (calls n).action), rfl,
        fun n => sim.represents c _ _ valid (along n).1 (along n).2,
        fun n => ⟨rfl, (sim.call valid (along n).1 (along n).2 (invoked n)).2⟩,
        eventually_disposed c _ _ rfl (fun _ => rfl)⟩ }

/-! ## What the hosts cannot move

The network's trusted state is its configuration (links, routes, gateways,
windows) and its clock. The configuration comes from the world's code at
creation and the clock from the times the world's driver steps with. The
hosts are the untrusted side: they choose the bytes of every packet and how
many to send. Nothing they choose moves either one. -/

/-- The times a history's steps were called with, in order. -/
def times (history : List VisibleEntry) : List Time :=
  history.filterMap (fun e => match e.action with
    | .step now _ _ => some now
    | .next _ => none)

/-- The step times of an erased run are the step times of the run. -/
theorem times_erase (mh : List Entry) :
    times (mh.map Entry.erase) = stepTimes (mh.map Entry.action) := by
  induction mh with
  | nil => rfl
  | cons e mh ih =>
    obtain ⟨before, a, o, after⟩ := e
    cases a with
    | step now source packets =>
      show now :: times (mh.map Entry.erase) = now :: stepTimes (mh.map Entry.action)
      rw [ih]
    | next port => exact ih

/-- Two configurations that are each the same as a third are the same. -/
theorem Config.Same.of_both {a b c : Config} (ac : a.Same c) (bc : b.Same c) : a.Same b :=
  ⟨ac.1.trans bc.1.symm, ac.2.1.trans bc.2.1.symm, ac.2.2.1.trans bc.2.2.1.symm,
    fun p => (ac.2.2.2 p).trans (bc.2.2.2 p).symm⟩

/-- After any execution the machine shows the configuration it was created
with, and its clock is the latest time a step was called with: both are fixed
by the creation and the step times alone. -/
theorem trusted_fixed {i : Implementation} (r : RequiredRefinement i) :
    ∀ c s history, c.Valid → Execution i c s history →
      (i.view s).config.Same c ∧ (i.view s).now = (times history).foldl max 0 := by
  intro c s history valid exec
  obtain ⟨model, mh, run, erased, rep⟩ := r.trace_lift c s history valid exec
  refine ⟨(r.routes_fixed c s history valid exec).1, ?_⟩
  rw [rep.2.1, run_clock run, ← erased, times_erase]

/-- Two executions of one configuration stepped at the same times show the
same configuration and the same clock, whatever packets were sent in either,
from whatever ports, and whatever was pulled. -/
theorem untrusted_cannot_move_trusted {i : Implementation} (r : RequiredRefinement i) :
    ∀ c s1 history1 s2 history2, c.Valid → Execution i c s1 history1 →
      Execution i c s2 history2 → times history1 = times history2 →
      (i.view s1).config.Same (i.view s2).config ∧ (i.view s1).now = (i.view s2).now := by
  intro c s1 history1 s2 history2 valid e1 e2 same
  obtain ⟨c1, n1⟩ := trusted_fixed r c s1 history1 valid e1
  obtain ⟨c2, n2⟩ := trusted_fixed r c s2 history2 valid e2
  refine ⟨c1.of_both c2, ?_⟩
  rw [n1, n2, same]

/-! ## The obligations are about real executions -/

/-- A run every machine can be asked to make: step times are 64-bit and every packet is shorter
than `2 ^ 32` bytes. -/
def Askable (history : List Entry) : Prop :=
  ∀ e ∈ history, ∀ now source packets, e.action = .step now source packets →
    now < Limit ∧ ∀ bytes ∈ packets, bytes.length < 2 ^ 32

/-- Every run starts at the initial state. -/
theorem run_start {c : Config} {start : State} {history : List Entry} {last : State}
    (run : Run c start history last) : start = initial c := by
  induction run with
  | empty => rfl
  | append _ _ ih => exact ih

/-- Implementation packets for a batch of byte strings a machine can index. -/
theorem packets_cover {i : Implementation} (r : RequiredRefinement i) (packets : List Bytes)
    (short : ∀ bytes ∈ packets, bytes.length < 2 ^ 32) :
    ∃ actual : List i.PacketBytes, actual.map i.bytes = packets := by
  induction packets with
  | nil => exact ⟨[], rfl⟩
  | cons b bs ih =>
    obtain ⟨p, ep⟩ := r.bytes_cover b (short b (by simp))
    obtain ⟨ps, eps⟩ := ih (fun x m => short x (List.mem_cons_of_mem _ m))
    exact ⟨p :: ps, by rw [List.map_cons, ep, eps]⟩

/-- An implementation that meets the obligations can make every askable run of the model on a
small configuration: some execution shows exactly the run's observations and ends in a machine
that stands for the run's last state. So the trace obligations are about real executions: every
packet the model delivers, drops or refuses, the implementation does too. -/
theorem realizes {i : Implementation} (r : RequiredRefinement i) (c : Config) (valid : c.Valid)
    (small : c.Small) : ∀ history last, Run c (initial c) history last → Askable history →
      ∃ s, Execution i c s (history.map Entry.erase) ∧ Represents i s last := by
  intro history last run
  generalize initial c = start at run
  induction run with
  | empty =>
    intro _
    obtain ⟨s, made⟩ := r.creation c valid small
    exact ⟨s, Execution.initial made, r.initialization c s valid made⟩
  | @append start history before a o after previous transition ih =>
    intro askable
    obtain ⟨s, exec, rep⟩ := ih (fun e m => askable e (List.mem_append_left _ m))
    have run0 : Run c (initial c) history before := run_start previous ▸ previous
    have given : Matches i c s (history.map Entry.erase) before := ⟨history, run0, rfl, rep⟩
    unfold Transition evaluate at transition
    cases a with
    | step now source packets =>
      simp only [Prod.mk.injEq] at transition
      obtain ⟨ea, eo⟩ := transition
      obtain ⟨timely, short⟩ := askable ⟨before, .step now source packets, o, after⟩
        (List.mem_append_right _ (List.mem_singleton.2 rfl)) now source packets rfl
      obtain ⟨actual, covered⟩ := packets_cover r packets short
      obtain ⟨after', output, invoked⟩ :=
        r.totality c s _ (Call.step now source actual) valid exec timely
      have extended := Execution.call exec invoked
      simp only [invoke, Option.map_eq_some_iff] at invoked
      obtain ⟨answer, stepped, er⟩ := invoked
      obtain ⟨rep', out⟩ := r.step_refines c s _ before now source actual answer.1 answer.2
        valid exec given stepped
      simp only [Prod.mk.injEq] at er
      obtain ⟨e1, e2⟩ := er
      rw [covered, ea] at rep'
      rw [covered] at out
      refine ⟨after', ?_, e1 ▸ rep'⟩
      have same : (⟨(Call.step now source actual : Call i).action, output⟩ : VisibleEntry) =
          Entry.erase ⟨before, .step now source packets, o, after⟩ := by
        rw [← e2, out, ← eo]
        simp only [Call.action, covered, Entry.erase, Observation.erase]
      rw [same] at extended
      rw [List.map_append]
      exact extended
    | next port =>
      simp only [Prod.mk.injEq] at transition
      obtain ⟨ea, eo⟩ := transition
      obtain ⟨after', output, invoked⟩ :=
        r.totality c s _ (Call.next port) valid exec trivial
      have extended := Execution.call exec invoked
      simp only [invoke, Option.map_eq_some_iff] at invoked
      obtain ⟨answer, pulled, er⟩ := invoked
      obtain ⟨rep', out⟩ := r.next_refines c s _ before port answer.1 answer.2
        valid exec given pulled
      simp only [Prod.mk.injEq] at er
      obtain ⟨e1, e2⟩ := er
      rw [ea] at rep'
      refine ⟨after', ?_, e1 ▸ rep'⟩
      have same : (⟨(Call.next port : Call i).action, output⟩ : VisibleEntry) =
          Entry.erase ⟨before, .next port, o, after⟩ := by
        rw [← e2, out, ← eo]
        simp only [Call.action, Entry.erase, Observation.erase]
      rw [same] at extended
      rw [List.map_append]
      exact extended

/-- The spec's example run (a packet taken, due, pulled) is askable. -/
theorem positive_askable : Askable positiveHistory := by
  intro e m now source packets act
  simp only [positiveHistory, List.mem_append, List.mem_singleton] at m
  rcases m with (rfl | rfl) | rfl
  · cases act
    exact ⟨by decide, by decide⟩
  · cases act
    exact ⟨by decide, by decide⟩
  · cases act

/-- The example that delivers to a gateway can be asked of an implementation. -/
theorem gateway_askable : Askable gatewayHistory := by
  intro e m now source packets act
  simp only [gatewayHistory, List.mem_append, List.mem_singleton] at m
  rcases m with (rfl | rfl) | rfl
  · cases act
    exact ⟨by decide, by decide⟩
  · cases act
    exact ⟨by decide, by decide⟩
  · cases act

/-! ## The model meets its own obligations -/

/-- Send one packet to the gateway, reach its deadline, then poll every port. -/
def gatewayCalls (n : Nat) : Action :=
  if n = 0 then .step 0 0 [outbound]
  else if n = 1 then .step 5 0 []
  else .next (n % 3)

def gatewayDue : State := (step outState 5 0 []).1
def gatewayDone : State := (next gatewayDue 2).1

/-- The clock stays at the packet's deadline after delivery. -/
def gatewayStates (n : Nat) : State :=
  if n = 0 then initial exampleConfig
  else if n = 1 then outState
  else if n = 2 then gatewayDue
  else gatewayDone

theorem gateway_follows : Follows exampleConfig gatewayStates gatewayCalls := by
  refine ⟨rfl, ?_⟩
  intro n
  by_cases h0 : n = 0
  · subst n; decide
  by_cases h1 : n = 1
  · subst n; decide
  by_cases h2 : n = 2
  · subst n; decide
  have next2 : n + 1 ≠ 2 := by omega
  have empty : gatewayDone.held = [] := by decide
  simp [gatewayStates, gatewayCalls, h0, h1, h2, next2,
    evaluate, next, chosen, empty]

/-- Fairness is possible with real traffic and a bounded clock. -/
theorem gateway_fair : Fair gatewayStates gatewayCalls := by
  have rows : ∀ n, (gatewayStates n).held =
      if n = 1 ∨ n = 2 then [⟨⟨0, 0, 0, outbound⟩, 2, 5, some 5⟩] else [] := by
    intro n
    by_cases h0 : n = 0
    · subst n; decide
    by_cases h1 : n = 1
    · subst n; decide
    by_cases h2 : n = 2
    · subst n; decide
    simp only [gatewayStates, h0, h1, h2, false_or, ↓reduceIte]
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro i h held due hd
    rw [rows] at held
    split at held
    · have same := List.mem_singleton.1 held
      subst h
      have hd' : 5 = due := Option.some.inj hd
      subst due
      refine ⟨max i 3, Nat.le_max_left _ _, ?_⟩
      have m0 : max i 3 ≠ 0 := by omega
      have m1 : max i 3 ≠ 1 := by omega
      have m2 : max i 3 ≠ 2 := by omega
      simp only [gatewayStates, m0, m1, m2, ↓reduceIte]
      decide
    · cases held
  · intro port start linked
    have hp : port < 3 := linked
    let j := 3 * (start + 1) + port
    have j1 : j ≠ 1 := by dsimp [j]; omega
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    simp [gatewayCalls, j1, j, Nat.add_mod, Nat.mod_eq_of_lt hp]
  · intro i h held waiting
    rw [rows] at held
    split at held
    · have same := List.mem_singleton.1 held
      subst h
      cases waiting
    · cases held

theorem gateway_states_trail : ∀ n, gatewayStates n = trail exampleConfig gatewayCalls n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [trail, ← ih]; exact (gateway_follows.2 n).symm

/-- The model as an implementation: it creates every configuration, packets
are byte strings, and `view` shows the state. -/
def reference : Implementation where
  Machine := State
  PacketBytes := Bytes
  StepResult := StepOutput
  NextResult := Option Delivery
  create c := some (initial c)
  step s now source packets := some (step s now source packets)
  next s port := some (next s port)
  view s := ⟨s.config, s.now, s.held.map (fun h => (h.packet.bytes, h.target, h.due)),
    s.taken, s.delivered, s.drops⟩
  bytes b := b
  stepResult := StepOutput.erase
  nextResult o := o.map Delivery.erase

def referenceSimulation : Simulation reference where
  Inv _ s model := s = model
  bytes_cover := fun bytes _ => ⟨bytes, rfl⟩
  creation := fun c _ _ => ⟨initial c, rfl⟩
  created := by
    intro c s _ made
    exact (Option.some.inj made).symm
  represents := by
    intro c s model _ _ same
    subst same
    exact ⟨⟨rfl, rfl, rfl, fun _ => Iff.rfl⟩, rfl, List.Perm.refl _, rfl, rfl, rfl⟩
  step_answers := fun _ _ _ _ _ _ _ _ _ _ => ⟨_, rfl⟩
  step_follows := by
    intro c s model now source packets after output _ _ same stepped
    subst same
    have e : step s now source packets = (after, output) := Option.some.inj stepped
    have ids : packets.map reference.bytes = packets := List.map_id packets
    rw [ids, e]
    exact ⟨rfl, rfl⟩
  next_answers := fun _ _ _ _ _ _ _ => ⟨_, rfl⟩
  next_follows := by
    intro c s model port after output _ _ same pulled
    subst same
    have e : next s port = (after, output) := Option.some.inj pulled
    rw [e]
    exact ⟨rfl, rfl⟩

/-- Every obligation holds of the model: they can be met together. -/
theorem reference_refines : RequiredRefinement reference :=
  RequiredRefinement.of_simulation referenceSimulation

/-- An implementation that refuses every configuration does not pass. -/
theorem refusing_fails : ¬ RequiredRefinement { reference with create := fun _ => none } := by
  intro r
  obtain ⟨s, made⟩ := r.creation exampleConfig example_config_valid example_config_small
  have refused : (none : Option State) = some s := made
  cases refused

#print axioms RequiredRefinement.of_simulation
#print axioms Simulation.realizes_calls
#print axioms trusted_fixed
#print axioms untrusted_cannot_move_trusted
#print axioms realizes
#print axioms positive_askable
#print axioms gateway_askable
#print axioms gateway_follows
#print axioms gateway_fair
#print axioms reference_refines
#print axioms refusing_fails

end NetworkSpec
