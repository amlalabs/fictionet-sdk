import HttpRelease

/-! The world of the full-stack statement, for any tower.

Two towers, one per side, and core's translated network between them. A
tower is any translated two-way machine (`Machines.Layer`): its steps from
below and above, its two outputs, and its constructor. The world's calls are
the translated functions. A call is one of:

* an agent's ingress: the frames are captured, then wait at the agent's port;
* a network step at a side's port on packets waiting there (the ones the
  network refuses wait again);
* a network pull at a side's port; what it gives waits for that side's tower;
* a tower call (`Composition.Called`): a step from below on everything that
  waits for it, a step from above on any commands, or a pull or skip of
  either output; what it gives down waits at its port.

A tower call shows in the history as the calls its `label` names, in order,
at the call's time: the first with the call itself, the rest one by one
before anything else is called. The labels name only tower calls
(`Inner`); ingress and network calls are the world's own.

Time does not go back and is a 64-bit world time. The world checks the
clock rule (`ClockView.permits`) on every call it shows. `LabelLaws` is
what a tower's labels owe the clock, and under it the check never refuses a
translated call (`moves_answer`); the network answers every call at a time
not before the last (`offers_answer`, `pulls_answer`); queued labels are
always shown (`shows_answer`); ingress is always possible (`world_capture`).

Proved for every tower, so it uses no lane theorem: the capture point, the
recorder, the clock, the network part of `DriverLayers`, and that each
tower's calls are a run of the translated machine from its constructor, so
`Refines` and `Starts` give a run of its spec (`tower_runs`). -/

namespace EndToEnd.Http.World
open Aeneas Aeneas.Std Result fictionet_core Machines
open EndToEnd.Composition (Path Called Taken ordered_run)

/-- A packet on the network: a Rust `Vec<u8>`. -/
abbrev Packet := NetModel.Packet

/-- One side's value replaced. -/
def set {α : Type} (f : Side → α) (side : Side) (v : α) : Side → α :=
  fun ep => if ep = side then v else f ep

@[simp] theorem set_same {α : Type} (f : Side → α) (side : Side) (v : α) :
    set f side v side = v := by
  simp [set]

@[simp] theorem set_other {α : Type} (f : Side → α) {side ep : Side} (v : α) (h : ep ≠ side) :
    set f side v ep = f ep := by
  simp [set, h]

/-- An agent's bytes as a packet. Bytes this platform cannot index cannot be
held in a Rust `Vec<u8>`, so they are captured and never offered. -/
def packetOf (b : Bytes) : Option Packet :=
  if h : b.length ≤ Usize.max then
    some (alloc.vec.Vec.from (b.map fun u => (⟨u.toBitVec⟩ : U8)) (by rw [List.length_map]; exact h))
  else none

/-- The packet offered is the agent's bytes. -/
theorem packetOf_bytes {b : Bytes} {p : Packet} (h : packetOf b = some p) :
    NetModel.bytesOf p = b := by
  unfold packetOf at h
  split at h
  · cases h
    simp only [NetModel.bytesOf, alloc.vec.Vec.from_val, NetHeader.specBytes, List.map_map]
    conv_rhs => rw [← List.map_id b]
    apply List.map_congr_left
    intro u _
    rfl
  · cases h

/-- Every byte string this platform can index is offered. -/
theorem packetOf_some (b : Bytes) (fits : b.length ≤ Usize.max) : ∃ p, packetOf b = some p := by
  simp [packetOf, fits]

/-- The calls a tower shows are its own: never ingress, the network, or a
physical write. -/
def Inner : Call → Prop
  | .ingress _ | .network _ | .writeExternal _ _ => False
  | _ => True

/-- A tower: the translated machine and constructor, how a delivered packet
is its input from below and a frame it gives down is a packet, and the calls
a tower call shows (the first, then the rest). -/
structure Tower (Cfg T B U W D : Type) where
  layer : Layer T B U W D
  new : Cfg → Result (Option T)
  arrive : Packet → B
  wire : D → Packet
  label : Side → Time → T → Composition.Event B U W D → T → Call × List Call

/-- The calls a tower call shows, in order. -/
def Tower.calls {Cfg T B U W D : Type} (tw : Tower Cfg T B U W D) (side : Side) (time : Time)
    (x : T) (ev : Composition.Event B U W D) (x' : T) : List Call :=
  (tw.label side time x ev x').1 :: (tw.label side time x ev x').2

/-- Each side's tower configuration and network port. -/
structure Config (Cfg : Type) where
  tower : Side → Cfg
  port : Side → NetworkSpec.Port

/-- The world between two calls. `trail` is each tower's calls so far and
`log` the persisted records; neither is read by a call. -/
structure State (T B U W D : Type) where
  net : NetRefines.translated.Machine
  tower : Side → Option T
  trail : Side → List (Composition.Event B U W D)
  inbox : Side → List B
  outbox : Side → List Packet
  pending : List Call
  last : Time
  tick : Side → Nat → Nat
  log : List Entry

variable {Cfg T B U W D : Type}

/-- The clock as the release statement reads it. -/
def State.view (s : State T B U W D) : ClockView := ⟨s.last.val, s.tick⟩

/-- The world after it shows `c` at `time`: the clock reads it and the log
captures it. -/
def State.record (s : State T B U W D) (time : Time) (c : Call) : State T B U W D :=
  { s with last := time, tick := (s.view.after ⟨time.val, c⟩).tick
           log := s.log ++ capture ⟨time.val, c⟩ }

theorem view_record (s : State T B U W D) (time : Time) (c : Call) :
    (s.record time c).view = s.view.after ⟨time.val, c⟩ := rfl

/-- Calls stamped with one time. -/
def stamp (time : Nat) (cs : List Call) : List Event := cs.map fun c => ⟨time, c⟩

/-- The frames a tower call gives down. -/
def sent : Composition.Event B U W D → List D
  | .nextDown o => o.toList
  | .skipDown xs n => xs.take n.val
  | _ => []

/-- A step's time is the call's time. -/
def Timed (time : Time) : Composition.Event B U W D → Prop
  | .below now _ _ _ => now = time
  | .above now _ _ _ => now = time
  | _ => True

/-- A step from below is offered everything that waits for the tower. -/
def Feeds (s : State T B U W D) (side : Side) : Composition.Event B U W D → Prop
  | .below _ offer _ _ => offer = s.inbox side
  | _ => True

/-- The world after a tower call: the tower, its trail, what it left of its
input from below, the frames it gave down, and the calls still to show. -/
def State.moved (tw : Tower Cfg T B U W D) (s : State T B U W D) (side : Side)
    (ev : Composition.Event B U W D) (x' : T) (more : List Call) : State T B U W D :=
  { s with
    tower := set s.tower side (some x')
    trail := set s.trail side (s.trail side ++ [ev])
    inbox := match ev with
      | .below _ _ rest _ => set s.inbox side rest
      | _ => s.inbox
    outbox := set s.outbox side (s.outbox side ++ (sent ev).map tw.wire)
    pending := more }

/-- A network step as the history shows it. -/
def offered (port now : Nat) (packets : List Packet) (r : NetRefines.StepResult) : Call :=
  .network ⟨.step now port (packets.map NetModel.bytesOf), .stepped (NetRefines.stepResult r)⟩

/-- A network pull as the history shows it. -/
def pulled (port : Nat) (o : Option (fictionet_core.net.Delivery Packet)) : Call :=
  .network ⟨.next port, .pulled (o.map NetModel.deliveryOf)⟩

/-- The world's calls. -/
inductive Step (tw : Tower Cfg T B U W D) (cfg : Config Cfg) :
    State T B U W D → Event → State T B U W D → Prop
  /-- The next queued call of the last tower call, at its time. -/
  | shows {s : State T B U W D} {c : Call} {rest : List Call} :
      s.pending = c :: rest → Inner c → s.view.permits ⟨s.last.val, c⟩ →
      Step tw cfg s ⟨s.last.val, c⟩ { s.record s.last c with pending := rest }
  /-- An agent offers frames. They are captured, then wait at the agent's
  port. While a tower call's calls are still shown, time stands still. -/
  | ingress {s : State T B U W D} {time : Time} {batch : List Bytes} :
      s.last.val ≤ time.val → (s.pending ≠ [] → time = s.last) →
      Step tw cfg s ⟨time.val, .ingress batch⟩
        { s.record time (.ingress batch) with
          outbox := set s.outbox .agent (s.outbox .agent ++ batch.filterMap packetOf) }
  /-- The network steps at a side's port on the first `n` packets waiting
  there. The ones it refuses wait again, first. -/
  | offer {s : State T B U W D} {side : Side} {n : Nat} {now : Time}
      {m : NetRefines.translated.Machine} {r : NetRefines.StepResult} :
      s.pending = [] → s.last.val ≤ now.val →
      NetRefines.stepAt s.net now.val (cfg.port side) ((s.outbox side).take n) = some (m, r) →
      Step tw cfg s ⟨now.val, offered (cfg.port side) now.val ((s.outbox side).take n) r⟩
        { s.record now (offered (cfg.port side) now.val ((s.outbox side).take n) r) with
          net := m, outbox := set s.outbox side (r.2.1 ++ (s.outbox side).drop n) }
  /-- The network gives what is due at a side's port; it waits for the tower. -/
  | pull {s : State T B U W D} {side : Side} {time : Time}
      {m : NetRefines.translated.Machine} {o : Option (fictionet_core.net.Delivery Packet)} :
      s.pending = [] → s.last.val ≤ time.val →
      NetRefines.nextAt s.net (cfg.port side) = some (m, o) →
      Step tw cfg s ⟨time.val, pulled (cfg.port side) o⟩
        { s.record time (pulled (cfg.port side) o) with
          net := m
          inbox := set s.inbox side (s.inbox side ++ (o.map fun d => tw.arrive d.packet).toList) }
  /-- A tower call that returned. -/
  | move {s : State T B U W D} {side : Side} {time : Time} {x x' : T}
      {ev : Composition.Event B U W D} {first : Call} {more : List Call} :
      s.pending = [] → s.tower side = some x → Timed time ev → Feeds s side ev →
      Called tw.layer x ev x' → tw.label side time x ev x' = (first, more) →
      (∀ c ∈ first :: more, Inner c) → Timely s.view (stamp time.val (first :: more)) →
      Step tw cfg s ⟨time.val, first⟩ ((s.record time first).moved tw side ev x' more)

/-- What a constructor built, if it returned a machine. -/
noncomputable def built (r : Result (Option T)) : Option T :=
  open Classical in
  if h : ∃ x, r = ok (some x) then some (Classical.choose h) else none

/-- A constructor that built a tower returned it. -/
theorem built_some {r : Result (Option T)} {x : T} (h : built r = some x) : r = ok (some x) := by
  unfold built at h
  split at h
  · rename_i made
    simp only [Option.some.injEq] at h
    subst h
    exact Classical.choose_spec made
  · cases h

theorem built_ok (x : T) : built (ok (some x)) = some x := by
  cases h : built (ok (some x)) with
  | none =>
    unfold built at h
    split at h
    · cases h
    · rename_i no
      exact absurd ⟨x, rfl⟩ no
  | some y =>
    have same := built_some h
    simp only [ok.injEq, Option.some.injEq] at same
    rw [same]

/-- The translated network made from the release medium. -/
noncomputable def startNet : NetRefines.translated.Machine :=
  Classical.choose (NetRefines.translated_refines.creation medium medium_valid medium_small)

theorem startNet_spec : NetRefines.translated.create medium = some startNet :=
  Classical.choose_spec (NetRefines.translated_refines.creation medium medium_valid medium_small)

noncomputable def start (tw : Tower Cfg T B U W D) (cfg : Config Cfg) : State T B U W D where
  net := startNet
  tower ep := built (tw.new (cfg.tower ep))
  trail _ := []
  inbox _ := []
  outbox _ := []
  pending := []
  last := 0#u64
  tick _ _ := 0
  log := []

/-- The world as the release statement's driver. -/
noncomputable def driver (tw : Tower Cfg T B U W D) (cfg : Config Cfg) : Driver (State T B U W D) :=
  ⟨start tw cfg, Step tw cfg, State.log⟩

variable {tw : Tower Cfg T B U W D} {cfg : Config Cfg}

theorem lt_limit (t : Time) : t.val < NetworkSpec.Limit := by
  show t.val < 2 ^ 64
  exact t.hBounds

/-! ## The release contracts -/

/-- An agent can always offer another batch. -/
theorem world_capture : CanCapture (driver tw cfg) := fun s _ =>
  ⟨_, s.last.val, Step.ingress (Nat.le_refl _) (fun _ => rfl)⟩

/-- The log is what the calls captured. -/
theorem world_recorder : RecorderContract (driver tw cfg) where
  start := rfl
  append := by
    intro s e t h
    change Step tw cfg s e t at h
    cases h <;> rfl

theorem view_start : (start tw cfg).view = {} := by
  show (⟨(0#u64).val, fun _ _ => 0⟩ : ClockView) = ⟨0, fun _ _ => 0⟩
  rfl

/-- Every call keeps the clock rule. -/
noncomputable def world_clock : ClockContract (driver tw cfg) where
  view := State.view
  start := view_start
  stamp := by
    intro s e t h
    change Step tw cfg s e t at h
    cases h with
    | shows _ _ ok => exact ⟨ok, rfl⟩
    | @ingress time _ le _ => exact ⟨⟨le, lt_limit time, trivial⟩, rfl⟩
    | @offer _ _ now _ _ _ le _ => exact ⟨⟨le, lt_limit now, rfl⟩, rfl⟩
    | @pull _ time _ _ _ le _ => exact ⟨⟨le, lt_limit time, trivial⟩, rfl⟩
    | move _ _ _ _ _ _ _ timely => exact ⟨timely.1, rfl⟩

theorem inner_net {c : Call} (h : Inner c) : netObs c = none := by
  cases c <;> first | rfl | exact (h : False).elim

/-- The world starts with the translated network made from the medium. -/
theorem world_net_start : NetRefines.translated.create medium = some (driver tw cfg).start.net :=
  startNet_spec

/-- Every network call the world shows is a call of the translated network,
and nothing else changes it. -/
theorem world_net_call : Tracks (driver tw cfg) State.net netObs NetCall := by
  intro s e t h
  change Step tw cfg s e t at h
  cases h with
  | shows _ inner _ => simp only [inner_net inner]; exact rfl
  | ingress => exact rfl
  | @offer side n now m r _ _ stepped =>
    dsimp only [offered, netObs]
    refine ⟨.step now.val (cfg.port side) ((s.outbox side).take n), rfl, ?_⟩
    simp [NetworkSpec.invoke, NetRefines.translated, stepped]
  | @pull side _ m o _ _ pulled =>
    dsimp only [World.pulled, netObs]
    refine ⟨.next (cfg.port side), rfl, ?_⟩
    simp [NetworkSpec.invoke, NetRefines.translated, pulled]
  | move _ _ _ _ _ _ inner _ =>
    simp only [inner_net (inner _ (List.mem_cons.mpr (Or.inl rfl)))]; exact rfl

/-- The world makes no physical write. -/
theorem world_no_write (h : Step tw cfg s e t) (port : Nat) (bytes : Bytes) :
    e.call ≠ .writeExternal port bytes := by
  cases h with
  | @shows c _ _ inner _ =>
    intro eq
    change c = _ at eq
    subst eq
    exact inner
  | @move _ _ _ _ _ first _ _ _ _ _ _ _ inner _ =>
    intro eq
    change first = _ at eq
    subst eq
    exact inner _ (List.mem_cons.mpr (Or.inl rfl))
  | _ => intro eq; cases eq

/-! ## Runs -/

theorem path_inv {P : State T B U W D → Prop}
    (step : ∀ {s e t}, Step tw cfg s e t → P s → P t)
    (run : Path (Step tw cfg) s h t) (p : P s) : P t := by
  induction run with
  | nil => exact p
  | cons called _ ih => exact ih (step called p)

theorem path_snoc {σ ε : Type} {move : σ → ε → σ → Prop} {s t u : σ} {h : List ε} {e : ε}
    (run : Path move s h t) (last : move t e u) : Path move s (h ++ [e]) u := by
  induction run with
  | nil => exact .cons last .nil
  | cons called _ ih => exact .cons called (ih last)

/-- The queued calls are tower calls and keep the clock rule. -/
abbrev Settled (s : State T B U W D) : Prop :=
  (∀ c ∈ s.pending, Inner c) ∧ Timely s.view (stamp s.last.val s.pending)

theorem step_settled (h : Step tw cfg s e t) (settled : Settled s) : Settled t := by
  cases h with
  | shows queued _ _ =>
    obtain ⟨inner, timely⟩ := settled
    rw [queued] at inner timely
    exact ⟨fun c hc => inner c (List.mem_cons.mpr (Or.inr hc)), timely.2⟩
  | @ingress time batch _ still =>
    by_cases idle : s.pending = []
    · refine ⟨?_, ?_⟩
      · intro c hc
        change c ∈ s.pending at hc
        rw [idle] at hc
        cases hc
      · change Timely _ (stamp _ s.pending)
        rw [idle]
        trivial
    · have same := still idle
      subst same
      exact settled
  | offer idle => exact ⟨fun c hc => (by change c ∈ s.pending at hc; rw [idle] at hc; cases hc),
      (by change Timely _ (stamp _ s.pending); rw [idle]; trivial)⟩
  | pull idle => exact ⟨fun c hc => (by change c ∈ s.pending at hc; rw [idle] at hc; cases hc),
      (by change Timely _ (stamp _ s.pending); rw [idle]; trivial)⟩
  | move _ _ _ _ _ _ inner timely =>
    exact ⟨fun c hc => inner c (List.mem_cons.mpr (Or.inr hc)), timely.2⟩

theorem settled_start : Settled (start tw cfg) := ⟨fun _ hc => (by cases hc), trivial⟩

/-- A queued call is always shown next. -/
theorem shows_answer (run : Path (Step tw cfg) (start tw cfg) h s) {c : Call} {rest : List Call}
    (queued : s.pending = c :: rest) :
    Step tw cfg s ⟨s.last.val, c⟩ { s.record s.last c with pending := rest } := by
  obtain ⟨inner, timely⟩ := path_inv (P := Settled) step_settled run settled_start
  rw [queued] at inner timely
  exact .shows queued (inner c (List.mem_cons.mpr (Or.inl rfl))) timely.1

/-- The network's machine is one an execution of the translated network
from the medium reaches. -/
abbrev Executed (s : State T B U W D) : Prop :=
  ∃ history, NetworkSpec.Execution NetRefines.translated medium s.net history

theorem step_executed (h : Step tw cfg s e t) (executed : Executed s) : Executed t := by
  obtain ⟨history, exec⟩ := executed
  cases h with
  | @offer side n now m r _ _ stepped =>
    exact ⟨_, .call (call := .step now.val (cfg.port side) ((s.outbox side).take n)) (after := m)
      (output := .stepped (NetRefines.stepResult r)) exec
      (by simp [NetworkSpec.invoke, NetRefines.translated, stepped])⟩
  | @pull side _ m o _ _ pulled =>
    exact ⟨_, .call (call := .next (cfg.port side)) (after := m)
      (output := .pulled (o.map NetModel.deliveryOf)) exec
      (by simp [NetworkSpec.invoke, NetRefines.translated, pulled])⟩
  | shows => exact ⟨history, exec⟩
  | ingress => exact ⟨history, exec⟩
  | move => exact ⟨history, exec⟩

theorem executed_start : Executed (start tw cfg) := ⟨[], .initial startNet_spec⟩

/-- The network steps at every port, on any waiting packets, at any time
not before the last. -/
theorem offers_answer (run : Path (Step tw cfg) (start tw cfg) h s) (idle : s.pending = [])
    (side : Side) (n : Nat) {now : Time} (le : s.last.val ≤ now.val) :
    ∃ m r, Step tw cfg s ⟨now.val, offered (cfg.port side) now.val ((s.outbox side).take n) r⟩
      { s.record now (offered (cfg.port side) now.val ((s.outbox side).take n) r) with
        net := m, outbox := set s.outbox side (r.2.1 ++ (s.outbox side).drop n) } := by
  obtain ⟨history, exec⟩ := path_inv (P := Executed) step_executed run executed_start
  obtain ⟨after, output, answered⟩ := NetRefines.translated_refines.totality medium s.net history
    (.step now.val (cfg.port side) ((s.outbox side).take n)) medium_valid exec (lt_limit now)
  cases stepped : NetRefines.stepAt s.net now.val (cfg.port side) ((s.outbox side).take n) with
  | none => simp [NetworkSpec.invoke, NetRefines.translated, stepped] at answered
  | some p => exact ⟨p.1, p.2, .offer idle le stepped⟩

/-- The network gives at every port at any time not before the last. -/
theorem pulls_answer (run : Path (Step tw cfg) (start tw cfg) h s) (idle : s.pending = [])
    (side : Side) {time : Time} (le : s.last.val ≤ time.val) :
    ∃ m o, Step tw cfg s ⟨time.val, pulled (cfg.port side) o⟩
      { s.record time (pulled (cfg.port side) o) with
        net := m
        inbox := set s.inbox side (s.inbox side ++ (o.map fun d => tw.arrive d.packet).toList) } := by
  obtain ⟨history, exec⟩ := path_inv (P := Executed) step_executed run executed_start
  obtain ⟨after, output, answered⟩ := NetRefines.translated_refines.totality medium s.net history
    (.next (cfg.port side)) medium_valid exec trivial
  cases pulledAt : NetRefines.nextAt s.net (cfg.port side) with
  | none => simp [NetworkSpec.invoke, NetRefines.translated, pulledAt] at answered
  | some p => exact ⟨p.1, p.2, .pull idle le pulledAt⟩

/-! ## The towers -/

/-- Each tower's calls so far are a run of the translated machine from what
its constructor built. -/
abbrev Trailed (tw : Tower Cfg T B U W D) (cfg : Config Cfg) (s : State T B U W D) : Prop :=
  ∀ side x, s.tower side = some x →
    ∃ x₀, built (tw.new (cfg.tower side)) = some x₀ ∧ Path (Called tw.layer) x₀ (s.trail side) x

theorem step_trailed (h : Step tw cfg s e t) (trailed : Trailed tw cfg s) : Trailed tw cfg t := by
  cases h with
  | @move side _ x x' ev _ _ _ hx _ _ called _ _ _ =>
    intro ep y hy
    by_cases same : ep = side
    · subst same
      simp only [State.moved, State.record, set_same, Option.some.injEq] at hy
      subst hy
      obtain ⟨x₀, made, run⟩ := trailed ep x hx
      exact ⟨x₀, made, by simpa [State.moved, State.record] using path_snoc run called⟩
    · simp only [State.moved, State.record, set_other _ _ same] at hy ⊢
      exact trailed ep y hy
  | shows => exact trailed
  | ingress => exact trailed
  | offer => exact trailed
  | pull => exact trailed

theorem trailed_start : Trailed tw cfg (start tw cfg) := fun _ _ made => ⟨_, made, .nil⟩

/-- A valid configuration gives each side a tower that stands for an initial
state of its spec. -/
theorem tower_started {A : Type} {Sp : Cfg → Spec A B U W D} {R : T → A → Prop}
    {Valid : Cfg → Prop} (starts : Starts tw.new Sp R Valid) (side : Side)
    (valid : Valid (cfg.tower side)) :
    ∃ x a, (start tw cfg).tower side = some x ∧ (Sp (cfg.tower side)).init a ∧ R x a := by
  obtain ⟨x, a, made, init, rel⟩ := starts.related valid
  refine ⟨x, a, ?_, init, rel⟩
  show built (tw.new (cfg.tower side)) = some x
  rw [made, built_ok]

/-- For any tower that refines its spec and starts in it, every tower in
every state the world reaches stands for the end of a run of its spec, whose
calls are the tower's calls in the world, each keeping the spec's invariant. -/
theorem tower_runs {A : Type} {Sp : Cfg → Spec A B U W D} {R : T → A → Prop}
    {Valid : Cfg → Prop} (starts : Starts tw.new Sp R Valid)
    (refines : ∀ c, Refines tw.layer (Sp c) R) (laws : ∀ c, (Sp c).Laws)
    (run : Path (Step tw cfg) (start tw cfg) h s) {side : Side} {x : T}
    (hx : s.tower side = some x) :
    ∃ a₀ a, (Sp (cfg.tower side)).init a₀ ∧
      Path (fun y e z => Taken (Sp (cfg.tower side)) y e z ∧ (Sp (cfg.tower side)).Inv z)
        a₀ (s.trail side) a ∧ R x a := by
  obtain ⟨x₀, made, calls⟩ := path_inv (P := Trailed tw cfg) step_trailed run trailed_start side x hx
  obtain ⟨result, e, related⟩ := starts (cfg.tower side)
  rw [built_some made] at e
  simp only [ok.injEq] at e
  subst e
  obtain ⟨a₀, init, rel⟩ := related
  obtain ⟨a, path, r⟩ := ordered_run (refines _) (laws _) calls rel ((laws _).inv_init init)
  exact ⟨a₀, a, init, path, r⟩

/-! ## The labels and the clock -/

/-- The clock after a list of calls. -/
def afterAll (v : ClockView) (es : List Event) : ClockView := es.foldl ClockView.after v

theorem afterAll_last (v : ClockView) (time : Nat) (c : Call) (cs : List Call) :
    (afterAll v (stamp time (c :: cs))).last = time := by
  induction cs generalizing v c with
  | nil => rfl
  | cons d ds ih => exact ih (v.after ⟨time, c⟩) d

/-- What a tower's labels owe the clock. `Agrees side x v` ties the tower's
own clocks to the clock view. It survives time going forward and the other
side's calls. From an agreeing view, a tower call's calls are tower calls,
keep the clock rule at a time not before the last, agree again after them,
and leave the other side's ticks alone. -/
structure LabelLaws (tw : Tower Cfg T B U W D) (cfg : Config Cfg) where
  Agrees : Side → T → ClockView → Prop
  start : ∀ {side x}, built (tw.new (cfg.tower side)) = some x → Agrees side x {}
  later : ∀ {side x v v'}, Agrees side x v → v.last ≤ v'.last → v'.tick side = v.tick side →
    Agrees side x v'
  inner : ∀ {side time x ev x'}, Called tw.layer x ev x' → ∀ c ∈ tw.calls side time x ev x', Inner c
  timely : ∀ {side time x ev x' v}, Agrees side x v → Timed time ev → Called tw.layer x ev x' →
    v.last ≤ time.val →
    Timely v (stamp time.val (tw.calls side time x ev x')) ∧
    Agrees side x' (afterAll v (stamp time.val (tw.calls side time x ev x'))) ∧
    ∀ ep, ep ≠ side → (afterAll v (stamp time.val (tw.calls side time x ev x'))).tick ep = v.tick ep

/-- Each tower agrees with the clock once the queued calls are shown. -/
abbrev Agreed (L : LabelLaws tw cfg) (s : State T B U W D) : Prop :=
  ∀ side x, s.tower side = some x → L.Agrees side x (afterAll s.view (stamp s.last.val s.pending))

theorem view_ingress (s : State T B U W D) (batch : List Bytes) :
    s.view.after ⟨s.last.val, .ingress batch⟩ = s.view := rfl

theorem agrees_idle {L : LabelLaws tw cfg} {s : State T B U W D} (agreed : Agreed L s)
    (idle : s.pending = []) {side : Side} {x : T} (hx : s.tower side = some x) :
    L.Agrees side x s.view := by
  have before := agreed side x hx
  rw [idle] at before
  exact before

theorem step_agreed (L : LabelLaws tw cfg) (h : Step tw cfg s e t) (agreed : Agreed L s) :
    Agreed L t := by
  cases h with
  | shows queued _ _ =>
    intro side x hx
    have := agreed side x hx
    rw [queued] at this
    exact this
  | @ingress time batch le still =>
    intro side x hx
    by_cases idle : s.pending = []
    · have before := agrees_idle agreed idle hx
      change L.Agrees side x (afterAll (s.view.after ⟨time.val, .ingress batch⟩)
        (stamp time.val s.pending))
      rw [idle]
      exact L.later before le rfl
    · have same := still idle
      subst same
      exact agreed side x hx
  | @offer side' n now m r idle le _ =>
    intro side x hx
    have before := agrees_idle agreed idle hx
    change L.Agrees side x (afterAll (s.view.after ⟨now.val, offered (cfg.port side') now.val ((s.outbox side').take n) r⟩) (stamp now.val s.pending))
    rw [idle]
    exact L.later before le rfl
  | @pull side' time m o idle le _ =>
    intro side x hx
    have before := agrees_idle agreed idle hx
    change L.Agrees side x (afterAll (s.view.after ⟨time.val, pulled (cfg.port side') o⟩) (stamp time.val s.pending))
    rw [idle]
    exact L.later before le rfl
  | @move side time x x' ev first more idle hx timed _ called labelled _ timely =>
    have calls : tw.calls side time x ev x' = first :: more := by
      simp [Tower.calls, labelled]
    have before := agrees_idle agreed idle hx
    have le : s.view.last ≤ time.val := timely.1.1
    obtain ⟨_, here, others⟩ := L.timely before timed called le
    rw [calls] at here others
    intro ep y hy
    change L.Agrees ep y (afterAll (s.view.after ⟨time.val, first⟩) (stamp time.val more))
    by_cases same : ep = side
    · subst same
      simp only [State.moved, State.record, set_same, Option.some.injEq] at hy
      subst hy
      exact here
    · simp only [State.moved, State.record, set_other _ _ same] at hy
      have other := agrees_idle agreed idle hy
      refine L.later other ?_ (others ep same)
      change s.view.last ≤ (afterAll s.view (stamp time.val (first :: more))).last
      rw [afterAll_last]
      exact le

theorem agreed_start (L : LabelLaws tw cfg) : Agreed L (start tw cfg) := by
  intro side x hx
  change L.Agrees side x (afterAll (start tw cfg).view [])
  rw [show afterAll (start tw cfg).view [] = {} from view_start]
  exact L.start hx

/-- Under the label laws, the world's clock check never refuses a tower
call: from every state the world reaches with nothing queued, every call of
a tower that returns, at a time not before the last, is a world call. -/
theorem moves_answer (L : LabelLaws tw cfg) (run : Path (Step tw cfg) (start tw cfg) h s)
    (idle : s.pending = []) {side : Side} {time : Time} {x x' : T}
    {ev : Composition.Event B U W D} (hx : s.tower side = some x) (timed : Timed time ev)
    (feeds : Feeds s side ev) (called : Called tw.layer x ev x') (le : s.last.val ≤ time.val) :
    Step tw cfg s ⟨time.val, (tw.label side time x ev x').1⟩
      ((s.record time (tw.label side time x ev x').1).moved tw side ev x'
        (tw.label side time x ev x').2) := by
  have before := agrees_idle (path_inv (P := Agreed L) (step_agreed L) run (agreed_start L)) idle hx
  obtain ⟨timely, _, _⟩ := L.timely before timed called le
  exact .move idle hx timed feeds called rfl (L.inner called) timely

#print axioms world_capture
#print axioms world_recorder
#print axioms world_clock
#print axioms world_net_start
#print axioms world_net_call
#print axioms packetOf_bytes
#print axioms world_no_write
#print axioms shows_answer
#print axioms offers_answer
#print axioms pulls_answer
#print axioms tower_started
#print axioms tower_runs
#print axioms moves_answer

end EndToEnd.Http.World
