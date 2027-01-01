module
public import Millis
public import Http1Engine.Lemmas.OverPipe.Room
public import Http1Engine.Effect.Http1.SettleLoop
public import Http1Engine.Effect.Http1.DirectedStep
public import StreamsProofs.Top.Over
@[expose] public section

/-! # The engine's own steps, run by run

`Pay` is what one of the engine's own steps carried, `RS` the step relation
of `RunStep` (`Http1EngineLengthBodyRun.lean`) read on a list of steps.
`upOf` is the octets of every `Data` event an engine took from below, in
order; `wsOf` the octets of every `Write` it gave down, write by write.

A received event, application command, engine step, stream command and
application event each have a run of the corresponding engine operations. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineOverPipe

open Http1EngineLengthBody

/-- What one of the engine's own steps carried: the time of a clock step,
the event a `take_below` took, the command a `command` carried out, what an
`advance` answered, the event pulled up and what was given down. -/
structure Pay (B H : Type) where
  now : fictionet_core.Time
  ev : fictionet_interface_byte_stream.Event B
  cmd : Command B H
  did : Bool
  up : Option (Event B)
  down : Option (fictionet_interface_byte_stream.Command B)

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- One of the engine's own steps, as in `RunStep`: kind 0 the clock, 1
`take_below` under `room_below`, 2 `advance`, 3 `command` under
`takes_command`, 4 an event pulled up, 5 a command given down. -/
def RS (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (k : Nat) (x : Pay B H)
    (s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  match k with
  | 0 => rules.Http1.time aR aM cB hH kK cC s x.now = ok s'
  | 1 => rules.Http1.room_below aR aM cB hH kK cC s = ok true ∧
         rules.Http1.receive_stream aR aM cB hH kK cC s x.ev = ok s'
  | 2 => rules.Http1.advance aR aM cB hH kK cC s = ok (x.did, s')
  | 3 => rules.Http1.takes_command aR aM cB hH kK cC s = ok true ∧
         rules.Http1.command aR aM cB hH kK cC s x.cmd = ok s'
  | 4 => Http1.give_above aR aM cB hH kK cC s = ok (x.up, s')
  | _ => Http1.give_below aR aM cB hH kK cC s = ok (x.down, s')

/-- The octets of a `Data` event. -/
def dataOct (aR : core.convert.AsRef B (Slice U8)) (ev : fictionet_interface_byte_stream.Event B) :
    List U8 :=
  match ev with
  | .Data sp =>
    match (fictionet_core.byte_stream.octets.Octets.bytes aR sp).match with
    | .ok s => s.val
    | _ => []
  | _ => []

/-- The octets of a `Write`. -/
def writeOct (aR : core.convert.AsRef B (Slice U8))
    (d : Option (fictionet_interface_byte_stream.Command B)) : List U8 :=
  match d with
  | some (.Write sp) =>
    match (fictionet_core.byte_stream.octets.Octets.bytes aR sp).match with
    | .ok s => s.val
    | _ => []
  | _ => []

/-- A `Write`, as its octets. -/
def writeOf (aR : core.convert.AsRef B (Slice U8))
    (d : Option (fictionet_interface_byte_stream.Command B)) : Option (List U8) :=
  match d with
  | some (.Write sp) => some (writeOct aR (some (.Write sp)))
  | _ => none

/-- A step of a run: its kind, what it carried, the state after it. -/
abbrev Step (B H K C : Type) (HEAD LINES PENDING USER WIRE : Usize) :=
  Nat × Pay B H × Http1 B H K C HEAD LINES PENDING USER WIRE

variable (aR : core.convert.AsRef B (Slice U8))

/-- The octets of every `Data` event the run took from below, in order. -/
def upOf (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) : List U8 :=
  l.flatMap fun x => if x.1 = 1 then dataOct aR x.2.1.ev else []

/-- The octets of every `Write` the run gave down, write by write. -/
def wsOf (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) : List (List U8) :=
  l.filterMap fun x => if x.1 = 5 then writeOf aR x.2.1.down else none

/-- The octets of every `Write` the run gave down, in order. -/
def downOf (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) : List U8 :=
  l.flatMap fun x => if x.1 = 5 then writeOct aR x.2.1.down else []

/-- Every `Data` event the run took is read by `Octets::bytes`. -/
def DataReads (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) : Prop :=
  ∀ x ∈ l, x.1 = 1 → ∀ sp, x.2.1.ev = .Data sp →
    ∃ s, fictionet_core.byte_stream.octets.Octets.bytes aR sp = ok s

/-- Every `Write` the run gave is read by `Octets::bytes`. -/
def WriteReads (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) : Prop :=
  ∀ x ∈ l, x.1 = 5 → ∀ sp, x.2.1.down = some (.Write sp) →
    ∃ s, fictionet_core.byte_stream.octets.Octets.bytes aR sp = ok s

variable {aR}

@[simp] theorem upOf_nil : upOf aR ([] : List (Step B H K C HEAD LINES PENDING USER WIRE)) = [] := rfl
@[simp] theorem wsOf_nil : wsOf aR ([] : List (Step B H K C HEAD LINES PENDING USER WIRE)) = [] := rfl

theorem upOf_append (l₁ l₂ : List (Step B H K C HEAD LINES PENDING USER WIRE)) :
    upOf aR (l₁ ++ l₂) = upOf aR l₁ ++ upOf aR l₂ := by
  simp [upOf]

theorem wsOf_append (l₁ l₂ : List (Step B H K C HEAD LINES PENDING USER WIRE)) :
    wsOf aR (l₁ ++ l₂) = wsOf aR l₁ ++ wsOf aR l₂ := by
  simp [wsOf]

/-- The writes, run together, are what the run gave down. -/
theorem wsOf_flatten (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) :
    (wsOf aR l).flatten = downOf aR l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [wsOf, downOf, List.filterMap_cons, List.flatMap_cons] at ih ⊢
    rw [← ih]
    by_cases hk : x.1 = 5
    · simp only [hk, ↓reduceIte]
      rcases hd : x.2.1.down with _ | c
      · simp [writeOf, writeOct]
      · cases c <;> simp [writeOf, writeOct]
    · simp [hk]

theorem DataReads.append {l₁ l₂ : List (Step B H K C HEAD LINES PENDING USER WIRE)}
    (h₁ : DataReads aR l₁) (h₂ : DataReads aR l₂) : DataReads aR (l₁ ++ l₂) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h₁ x hx
  · exact h₂ x hx

theorem WriteReads.append {l₁ l₂ : List (Step B H K C HEAD LINES PENDING USER WIRE)}
    (h₁ : WriteReads aR l₁) (h₂ : WriteReads aR l₂) : WriteReads aR (l₁ ++ l₂) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h₁ x hx
  · exact h₂ x hx

/-! ## Runs read as functions, and functions as runs -/

theorem run_of_fn {S X : Type} {R : S → Nat → X → S → Prop} (L : Nat) (st : Nat → S)
    (k : Nat → Nat) (x : Nat → X) (h : ∀ i < L, R (st i) (k i) (x i) (st (i + 1))) :
    Run R (st 0) ((List.range L).map fun i => (k i, x i, st (i + 1))) (st L) := by
  induction L with
  | zero => exact .nil _
  | succ L ih =>
    rw [List.range_succ, List.map_append]
    exact (ih fun i hi => h i (by omega)).append (.cons (h L (by omega)) (.nil _))

theorem flatMap_ite {α β : Type} (p : α → Prop) [DecidablePred p] (f : α → List β) (l : List α) :
    (l.flatMap fun a => if p a then f a else []) = (l.filter fun a => decide (p a)).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [h, ih]

theorem range_flatMap {α β : Type} (d : α) (g : α → List β) :
    ∀ l : List α, ((List.range l.length).flatMap fun i => g (nth d l i)) = l.flatMap g
  | [] => by simp
  | a :: l => by
    have ih := range_flatMap d g l
    have hs : ∀ i, nth d (a :: l) (i + 1) = nth d l i := fun _ => rfl
    have h0 : nth d (a :: l) 0 = a := rfl
    simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, h0, List.flatMap_map, hs, ih]

theorem mem_nth {α : Type} (d : α) : ∀ (l : List α) (i : Nat), i < l.length → nth d l i ∈ l
  | [], _, h => by simp at h
  | a :: _, 0, _ => by simp [nth]
  | _ :: l, i + 1, h => by
    simp only [nth]
    exact List.mem_cons_of_mem _ (mem_nth d l i (by simpa using h))

variable (aR) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-! ## What each call is made of -/

/-- Postcondition of a single-event step from below as a run of the engine's own steps. -/
structure FedRunPost
    (u u₁ : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_interface_byte_stream.Event B)
    (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) : Prop where
  run : Run (RS aR aM cB hH kK cC) u l u₁
  up : upOf aR l = dataOct aR ev
  ws : wsOf aR l = []
  ev_eq : ∀ y ∈ l, y.1 = 1 → y.2.1.ev = ev
  no_down : ∀ y ∈ l, y.1 ≠ 5

/-- A step from below with one event that it took: a run in which that
event is taken once and nothing is given down. -/
theorem fed_run (u u₁ : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time)
    (ev : fictionet_interface_byte_stream.Event B)
    (taken : Http1.take_below aR aM cB hH kK cC u now ev = ok (.Ok (), u₁)) :
    ∃ l, FedRunPost aR aM cB hH kK cC u u₁ ev l := by
  obtain ⟨d, hp⟩ := one_step aR aM cB hH kK cC u u₁ now ev taken
  let pay : Nat → Pay B H := fun i =>
    { now := d.tm i, ev := d.evs i, cmd := .Close, did := d.did i, up := none, down := none }
  have hk : ∀ i < d.len, d.kind i ≤ 2 := by
    intro i hi
    have := hp.steps i hi
    match hki : d.kind i, this with
    | 0, _ => omega
    | 1, _ => omega
    | 2, _ => omega
    | k + 3, h' => exact h'.elim
  have hrs : ∀ i < d.len, RS aR aM cB hH kK cC (d.st i) (d.kind i) (pay i) (d.st (i + 1)) := by
    intro i hi
    have := hp.steps i hi
    match hki : d.kind i, this with
    | 0, h' => exact h'
    | 1, h' => exact h'
    | 2, h' => exact h'
    | k + 3, h' => exact h'.elim
  have hr := run_of_fn d.len d.st d.kind pay hrs
  rw [hp.st0, hp.stL] at hr
  refine ⟨_, { run := hr, up := ?_, ws := ?_, ev_eq := ?_, no_down := ?_ }⟩
  · simp only [upOf, List.flatMap_map]
    rw [flatMap_ite (fun i => d.kind i = 1) (fun i => dataOct aR (pay i).ev)]
    have : ((List.range d.len).filter fun i => decide (d.kind i = 1)).flatMap
          (fun i => dataOct aR (pay i).ev) =
        (((List.range d.len).filter fun i => decide (d.kind i = 1)).map d.evs).flatMap (dataOct aR) := by
      rw [List.flatMap_map]
    rw [this, hp.taken]
    simp
  · simp only [wsOf, List.filterMap_map, List.filterMap_eq_nil_iff, List.mem_range, Function.comp_apply]
    intro i hi
    have := hk i hi
    simp only [show d.kind i ≠ 5 by omega, ↓reduceIte]
  · intro y hy hy1
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    have hmem : d.evs i ∈ ((List.range d.len).filter fun i => decide (d.kind i = 1)).map d.evs :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hy1⟩)
    rw [hp.taken] at hmem
    simpa using hmem
  · intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    have := hk i hi
    show d.kind i ≠ 5
    omega

/-- The ordered octets of an event waiting at the lower port. -/
def pendingOct (ev : Option (fictionet_interface_byte_stream.Event B)) : List U8 :=
  ev.elim [] (dataOct aR)

/-- The caller can read the bytes of a pending data event. -/
def PendingReads (ev : Option (fictionet_interface_byte_stream.Event B)) : Prop :=
  ∀ sp, ev = some (.Data sp) →
    ∃ s, fictionet_core.byte_stream.octets.Octets.bytes aR sp = ok s

/-- Taking an event consumes it. Refusing it leaves the state and item in place. -/
def Delivery (u u' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (t : fictionet_core.Time) (ev : fictionet_interface_byte_stream.Event B)
    (pending : Option (fictionet_interface_byte_stream.Event B)) : Prop :=
  (Http1.take_below aR aM cB hH kK cC u t ev = ok (.Ok (), u') ∧ pending = none) ∨
  (Http1.take_below aR aM cB hH kK cC u t ev = ok (.Err ev, u) ∧ u' = u ∧ pending = some ev)

/-- One read or retry offers at most one event. -/
def Feed (u u' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (t : fictionet_core.Time) (ev pending : Option (fictionet_interface_byte_stream.Event B)) : Prop :=
  match ev with
  | none => u' = u ∧ pending = none
  | some x => Delivery aR aM cB hH kK cC u u' t x pending

private theorem dataOf_one (ev : fictionet_interface_byte_stream.Event B) {os : List U8}
    (data : Streams.Over.DataOf aR [.fed ev] os) :
    dataOct aR ev = os ∧ ∀ sp, ev = .Data sp →
      ∃ s, fictionet_core.byte_stream.octets.Octets.bytes aR sp = ok s := by
  cases data with
  | data reads tail =>
    cases tail
    obtain ⟨bytes, hbytes, rfl⟩ := reads
    refine ⟨by simp [dataOct, hbytes], fun sp h => ?_⟩
    cases h
    exact ⟨bytes, hbytes⟩
  | other noData tail =>
    cases tail
    refine ⟨?_, fun sp h => False.elim (noData sp (congrArg Streams.Over.Act.fed h))⟩
    cases ev with
    | Data sp => exact False.elim (noData sp rfl)
    | _ => rfl

/-- A provider read identifies the octets of the single event it offers. -/
theorem offered_octets {ev : Option (fictionet_interface_byte_stream.Event B)} {os : List U8}
    (data : Streams.Over.DataOf aR (ev.toList.map .fed) os) :
    pendingOct aR ev = os ∧ PendingReads aR ev := by
  cases ev with
  | none =>
    cases data
    exact ⟨rfl, by simp [PendingReads]⟩
  | some ev =>
    obtain ⟨octets, reads⟩ := dataOf_one aR ev data
    exact ⟨octets, fun sp eq => reads sp (Option.some.inj eq)⟩

structure FeedRunPost (u u' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (t : fictionet_core.Time) (ev pending : Option (fictionet_interface_byte_stream.Event B))
    (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) : Prop where
  run : Run (RS aR aM cB hH kK cC) u l u'
  observed : upOf aR l ++ pendingOct aR pending = pendingOct aR ev
  reads : DataReads aR l
  pendingReads : PendingReads aR pending
  noWrites : wsOf aR l = []
  writeReads : WriteReads aR l
  skips : ∀ input, ev = some input →
    Http1.take_below aR aM cB hH kK cC u t input = ok (.Err input, u) → l = []

/-- A readable offered event contributes either one intake or a pending item. -/
theorem feed_run {u u' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {t : fictionet_core.Time} {ev pending : Option (fictionet_interface_byte_stream.Event B)}
    (feed : Feed aR aM cB hH kK cC u u' t ev pending) (read : PendingReads aR ev) :
    ∃ l, FeedRunPost aR aM cB hH kK cC u u' t ev pending l := by
  cases ev with
  | none =>
    obtain ⟨rfl, rfl⟩ := (show u' = u ∧ pending = none from feed)
    exact ⟨[], {
      run := .nil _
      observed := rfl
      reads := by simp [DataReads]
      pendingReads := by simp [PendingReads]
      noWrites := rfl
      writeReads := by simp [WriteReads]
      skips := by simp
    }⟩
  | some ev =>
    rcases (show Delivery aR aM cB hH kK cC u u' t ev pending from feed) with
      ⟨taken, rfl⟩ | ⟨_, rfl, rfl⟩
    · obtain ⟨l, h⟩ := fed_run aR aM cB hH kK cC u u' t ev taken
      refine ⟨l, {
        run := h.run
        observed := by simpa [pendingOct] using h.up
        reads := ?_
        pendingReads := by simp [PendingReads]
        noWrites := h.ws
        writeReads := fun y hy kind => False.elim (h.no_down y hy kind)
        skips := ?_
      }⟩
      · intro y hy kind sp hev
        exact read sp (congrArg some ((h.ev_eq y hy kind).symm.trans hev))
      · intro input equal refused
        cases equal
        rw [taken] at refused
        simp at refused
    · exact ⟨[], {
        run := .nil _
        observed := rfl
        reads := by simp [DataReads]
        pendingReads := read
        noWrites := rfl
        writeReads := by simp [WriteReads]
        skips := fun _ _ _ => rfl
      }⟩

/-- One command given down, or none. -/
theorem gave_run (u u₁ : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (d : Option (fictionet_interface_byte_stream.Command B))
    (h : Http1.give_below aR aM cB hH kK cC u = ok (d, u₁)) :
    Run (RS aR aM cB hH kK cC) u
      [(5, { now := Machines.moment 0#u64, ev := .Closed, cmd := .Close, did := false, up := none, down := d }, u₁)] u₁ :=
  .cons h (.nil _)

/-- The engine advances its clock before taking one admitted command. -/
theorem above_run (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (t : fictionet_core.Time) (cmd : Command B H)
    (h : Http1.take_above aR aM cB hH kK cC s t cmd = ok (.Ok (), s')) :
    ∃ l, Run (RS aR aM cB hH kK cC) s l s' ∧ ∀ y ∈ l, y.1 ≠ 1 ∧ y.1 ≠ 5 := by
  obtain ⟨room, u, time, command⟩ := take_above_readback aR aM cB hH kK cC s s' t cmd h
  have ready := (Http1EngineRuns.http1_time_room_above aR aM cB hH kK cC s u t time).trans room
  let x : Pay B H := { now := t, ev := .Closed, cmd, did := false, up := none, down := none }
  refine ⟨[(0, x, u), (3, x, s')], .cons time (.cons ⟨ready, command⟩ (.nil _)), ?_⟩
  simp

/-- An engine step advances its clock and runs its enabled internal steps. -/
theorem step_run (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (t : fictionet_core.Time) (did : Bool)
    (h : Http1.step aR aM cB hH kK cC s t = ok (did, s')) :
    ∃ l, Run (RS aR aM cB hH kK cC) s l s' ∧ ∀ y ∈ l, y.1 ≠ 1 ∧ y.1 ≠ 5 := by
  rw [step_eq] at h
  obtain ⟨u, time, settle⟩ := Streams.Over.bind_ok_inv h
  let pay : Bool → Pay B H := fun b =>
    { now := t, ev := .Closed, cmd := .Close, did := b, up := none, down := none }
  rw [settle_eq aR aM cB hH kK cC] at settle
  obtain ⟨l, run, kinds⟩ := settle_loop_run aR aM cB hH kK cC
    (RS aR aM cB hH kK cC) pay (fun _ _ _ advance => advance) u false _ settle
  refine ⟨(0, pay false, u) :: l, .cons time run, ?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · change (0 : Nat) ≠ 1 ∧ (0 : Nat) ≠ 5
    decide
  · simp [kinds y hy]

/-- The stream's command closure calls the engine once, returning the
    command and the exact engine state after the call. -/
def streamCommands :
    core.ops.function.FnMut (Http1 B H K C HEAD LINES PENDING USER WIRE) Unit
      (Option (fictionet_interface_byte_stream.Command B)) where
  FnOnceInst := { call_once := fun s _ => do
    let (cmd, _) ← Http1.give_below aR aM cB hH kK cC s
    ok cmd }
  call_mut := fun s _ => Http1.give_below aR aM cB hH kK cC s

structure GivesRunPost (u u' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (l : List (Step B H K C HEAD LINES PENDING USER WIRE))
    (acts : List (Streams.Over.Act B)) : Prop where
  run : Run (RS aR aM cB hH kK cC) u l u'
  noUp : upOf aR l = []
  reads : DataReads aR l
  writes : ∀ ws, Streams.Over.WritesOf aR acts ws → wsOf aR l = ws ∧ WriteReads aR l

/-- Every command observed by the stream comes from the engine, in the
same order and with the same octets. The call gives no input to the engine. -/
theorem gives_run {u u' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {acts : List (Streams.Over.Act B)}
    (h : Streams.Over.Gives (streamCommands aR aM cB hH kK cC) u acts u') :
    ∃ l, GivesRunPost aR aM cB hH kK cC u u' l acts := by
  induction h with
  | nil u =>
    refine ⟨[], { run := .nil _, noUp := rfl, reads := by simp [DataReads], writes := ?_ }⟩
    intro ws hw
    cases hw
    exact ⟨rfl, by simp [WriteReads]⟩
  | @gave u u₁ u' acts cmd call _ ih =>
    obtain ⟨l, previous⟩ := ih
    let pay : Pay B H :=
      { now := Machines.moment 0#u64, ev := .Closed, cmd := .Close, did := false, up := none, down := some cmd }
    refine ⟨(5, pay, u₁) :: l, {
      run := .cons call previous.run
      noUp := ?_
      reads := ?_
      writes := ?_
    }⟩
    · simpa [upOf] using previous.noUp
    · intro y hy kind sp ev
      rcases List.mem_cons.mp hy with rfl | hy
      · simp at kind
      · exact previous.reads y hy kind sp ev
    · intro ws hw
      cases hw with
      | @write sp w ws' _ hrd hw' =>
        obtain ⟨hw, hra⟩ := previous.writes _ hw'
        obtain ⟨bytes, hbytes, rfl⟩ := hrd
        refine ⟨by simp [wsOf, pay, writeOf, writeOct, hbytes] at hw ⊢; exact hw,
          fun y hy hy5 sp' he => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simp only [pay, Option.some.injEq, fictionet_interface_byte_stream.Command.Write.injEq] at he
          subst he
          exact ⟨bytes, hbytes⟩
        · exact hra y hy hy5 sp' he
      | other hne hw' =>
        obtain ⟨hw, hra⟩ := previous.writes _ hw'
        have noWrite : writeOf aR (some cmd) = none := by
          cases cmd with
          | Write sp => exact absurd rfl (hne sp)
          | _ => rfl
        refine ⟨by simp [wsOf, pay, noWrite] at hw ⊢; exact hw, fun y hy hy5 sp' he => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact False.elim (hne sp' (congrArg Streams.Over.Act.gave (Option.some.inj he)))
        · exact hra y hy hy5 sp' he
  | @idle u u₁ u' acts call _ ih =>
    obtain ⟨l, previous⟩ := ih
    let pay : Pay B H :=
      { now := Machines.moment 0#u64, ev := .Closed, cmd := .Close, did := false, up := none, down := none }
    refine ⟨(5, pay, u₁) :: l, {
      run := .cons call previous.run
      noUp := ?_
      reads := ?_
      writes := ?_
    }⟩
    · simpa [upOf] using previous.noUp
    · intro y hy kind sp ev
      rcases List.mem_cons.mp hy with rfl | hy
      · simp at kind
      · exact previous.reads y hy kind sp ev
    · intro ws hw
      cases hw with
      | other _ hw' =>
        obtain ⟨hw, hra⟩ := previous.writes _ hw'
        refine ⟨by simp [wsOf, pay, writeOf] at hw ⊢; exact hw, fun y hy hy5 sp' he => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [pay] at he
        · exact hra y hy hy5 sp' he

/-- One event pulled up. -/
theorem pull_run (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (up : Option (Event B))
    (h : Http1.give_above aR aM cB hH kK cC s = ok (up, s')) :
    Run (RS aR aM cB hH kK cC) s
      [(4, { now := Machines.moment 0#u64, ev := .Closed, cmd := .Close, did := false, up := up, down := none }, s')] s' :=
  .cons h (.nil _)

end Http1EngineOverPipe
