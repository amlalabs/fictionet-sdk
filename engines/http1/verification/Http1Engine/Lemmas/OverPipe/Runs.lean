module
public import Http1Engine.Lemmas.OverPipe.Room
@[expose] public section

/-! # The engine's own steps, run by run

`Pay` is what one of the engine's own steps carried, `RS` the step relation
of `RunStep` (`Http1EngineLengthBodyRun.lean`) read on a list of steps.
`upOf` is the octets of every `Data` event an engine took from below, in
order; `wsOf` the octets of every `Write` it gave down, write by write.

What each call an engine is made is, as a run of its own steps:
* `acts_run`: the events and commands `Over::poll` moved (`Streams.Over.Acts`):
  each event fed is one step from below with that event taken once
  (`one_step`), each command given one `next` of `Source<Down<Command>>`;
* `above_run`: a step from above (`entry_above`), which takes no event and
  gives nothing down;
* `pull_run`: one event pulled up. -/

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
         rules.Http1.take_below aR aM cB hH kK cC s x.ev = ok s'
  | 2 => rules.Http1.advance aR aM cB hH kK cC s = ok (x.did, s')
  | 3 => rules.Http1.takes_command aR aM cB hH kK cC s = ok true ∧
         rules.Http1.command aR aM cB hH kK cC s x.cmd = ok s'
  | 4 => Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC s = ok (x.up, s')
  | _ => Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC s = ok (x.down, s')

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
    (ev : fictionet_interface_byte_stream.Event B) (x : Option fictionet_core.Time)
    (h : Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC (Streams.Over.one B) u
      now (some ev : One B) = ok (x, u₁, (none : One B))) :
    ∃ l, FedRunPost aR aM cB hH kK cC u u₁ ev l := by
  obtain ⟨d, hp⟩ := one_step aR aM cB hH kK cC u u₁ now ev x h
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

/-- One command given down, or none. -/
theorem gave_run (u u₁ : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (d : Option (fictionet_interface_byte_stream.Command B))
    (h : Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC u = ok (d, u₁)) :
    Run (RS aR aM cB hH kK cC) u
      [(5, { now := 0#u64, ev := .Closed, cmd := .Close, did := false, up := none, down := d }, u₁)] u₁ :=
  .cons h (.nil _)

/-- A step from above: the engine's own steps, taking no event and giving
nothing down. -/
theorem above_run {J : Type}
    (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (src src' : J)
    (w : Option fictionet_core.Time)
    (h : Http1.Insts.Fictionet_codecMachineSMDownCommand.step aR aM cB hH kK cC inst s t src
      = ok (w, s', src')) :
    ∃ l, Run (RS aR aM cB hH kK cC) s l s' ∧ (∀ y ∈ l, y.1 ≠ 1 ∧ y.1 ≠ 5) := by
  obtain ⟨d, hp⟩ := entry_above_post aR aM cB hH kK cC s s' t J inst src src' w h
  let pay : Nat → Pay B H := fun i =>
    { now := d.now i, ev := .Closed, cmd := d.cmd i, did := d.did i, up := none, down := none }
  have hk : ∀ i < d.len, d.kind i = 0 ∨ d.kind i = 2 ∨ d.kind i = 3 := by
    intro i hi
    have := hp.steps i hi
    match hki : d.kind i, this with
    | 0, _ => omega
    | 1, h' => exact h'.elim
    | 2, _ => omega
    | 3, _ => omega
    | k + 4, h' => exact h'.elim
  have hrs : ∀ i < d.len, RS aR aM cB hH kK cC (d.st i) (d.kind i) (pay i) (d.st (i + 1)) := by
    intro i hi
    have := hp.steps i hi
    match hki : d.kind i, this with
    | 0, h' => exact h'
    | 1, h' => exact h'.elim
    | 2, h' => exact h'
    | 3, h' => exact h'
    | k + 4, h' => exact h'.elim
  have hr := run_of_fn d.len d.st d.kind pay hrs
  rw [hp.st0, hp.stL] at hr
  refine ⟨_, hr, fun y hy => ?_⟩
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  have := hk i hi
  show d.kind i ≠ 1 ∧ d.kind i ≠ 5
  omega

/-- The events and commands one poll moved, as a run of the engine's own
steps: what it took from below is the octets of the `Data` events fed, what
it gave down the octets of the `Write`s given, all of them read. -/
theorem acts_run {u u' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {acts : List (Streams.Over.Act B)}
    (h : Streams.Over.Acts
      (Http1.Insts.Fictionet_codecMachineSMUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (Http1.Insts.Fictionet_codecMachineRoomUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (Http1.Insts.Fictionet_codecMachineSourceDownCommand HEAD LINES PENDING USER WIRE aR aM cB hH kK
        cC) u acts u') :
    ∃ l, Run (RS aR aM cB hH kK cC) u l u' ∧
      (∀ os, Streams.Over.DataOf aR acts os → upOf aR l = os ∧ DataReads aR l) ∧
      (∀ ws, Streams.Over.WritesOf aR acts ws → wsOf aR l = ws ∧ WriteReads aR l) := by
  induction h with
  | nil u =>
    refine ⟨[], .nil _, fun os hd => ?_, fun ws hw => ?_⟩
    · cases hd; exact ⟨rfl, by simp [DataReads]⟩
    · cases hw; exact ⟨rfl, by simp [WriteReads]⟩
  | @fed u u₁ u' acts ev now x hroom hstep _ ih =>
    obtain ⟨l₂, hr₂, hd₂, hw₂⟩ := ih
    obtain ⟨l₁, hfed⟩ := fed_run aR aM cB hH kK cC u u₁ now ev x hstep
    refine ⟨l₁ ++ l₂, hfed.run.append hr₂, fun os hd => ?_, fun ws hw => ?_⟩
    · rw [upOf_append, hfed.up]
      cases hd with
      | @data sp w os' _ hrd hd' =>
        obtain ⟨hu, hra⟩ := hd₂ os' hd'
        obtain ⟨s, hs, rfl⟩ := hrd
        refine ⟨by simp [dataOct, hs, hu], DataReads.append (fun y hy hy1 sp' he => ?_) hra⟩
        rw [hfed.ev_eq y hy hy1] at he
        cases he
        exact ⟨s, hs⟩
      | other hne hd' =>
        obtain ⟨hu, hra⟩ := hd₂ _ hd'
        refine ⟨?_, DataReads.append (fun y hy hy1 sp' he => ?_) hra⟩
        · have : dataOct aR ev = [] := by
            cases ev with
            | Data sp => exact absurd rfl (hne sp)
            | _ => rfl
          rw [this, hu]; rfl
        · rw [hfed.ev_eq y hy hy1] at he
          exact absurd (by rw [he]) (hne sp')
    · rw [wsOf_append, hfed.ws, List.nil_append]
      cases hw with
      | other _ hw' =>
        obtain ⟨hw, hra⟩ := hw₂ _ hw'
        exact ⟨hw, WriteReads.append (fun y hy hy5 => absurd hy5 (hfed.no_down y hy)) hra⟩
  | @gave u u₁ u' acts cmd hn _ ih =>
    obtain ⟨l₂, hr₂, hd₂, hw₂⟩ := ih
    refine ⟨(5, { now := 0#u64, ev := .Closed, cmd := .Close, did := false, up := none, down := some cmd }, u₁) :: l₂,
      .cons (gave_run aR aM cB hH kK cC u u₁ (some cmd) hn |> fun h => by cases h; assumption) hr₂,
      fun os hd => ?_, fun ws hw => ?_⟩
    · cases hd with
      | other _ hd' =>
        obtain ⟨hu, hra⟩ := hd₂ _ hd'
        refine ⟨by simp [upOf] at hu ⊢; exact hu, fun y hy hy1 => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simp at hy1
        · exact hra y hy hy1
    · cases hw with
      | @write sp w ws' _ hrd hw' =>
        obtain ⟨hw, hra⟩ := hw₂ _ hw'
        obtain ⟨s, hs, rfl⟩ := hrd
        refine ⟨by simp [wsOf, writeOf, writeOct, hs] at hw ⊢; exact hw, fun y hy hy5 sp' he => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simp only [Option.some.injEq, fictionet_interface_byte_stream.Command.Write.injEq] at he
          subst he
          exact ⟨s, hs⟩
        · exact hra y hy hy5 sp' he
      | other hne hw' =>
        obtain ⟨hw, hra⟩ := hw₂ _ hw'
        have hnw : writeOf aR (some cmd) = none := by
          cases cmd with
          | Write sp => exact absurd rfl (hne sp)
          | _ => rfl
        refine ⟨by simp [wsOf, hnw] at hw ⊢; exact hw, fun y hy hy5 sp' he => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simp only [Option.some.injEq] at he
          exact absurd (by rw [he]) (hne sp')
        · exact hra y hy hy5 sp' he
  | @idle u u₁ u' acts hn _ ih =>
    obtain ⟨l₂, hr₂, hd₂, hw₂⟩ := ih
    refine ⟨(5, { now := 0#u64, ev := .Closed, cmd := .Close, did := false, up := none, down := none }, u₁) :: l₂,
      .cons (gave_run aR aM cB hH kK cC u u₁ none hn |> fun h => by cases h; assumption) hr₂,
      fun os hd => ?_, fun ws hw => ?_⟩
    · cases hd with
      | other _ hd' =>
        obtain ⟨hu, hra⟩ := hd₂ _ hd'
        refine ⟨by simp [upOf] at hu ⊢; exact hu, fun y hy hy1 => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simp at hy1
        · exact hra y hy hy1
    · cases hw with
      | other _ hw' =>
        obtain ⟨hw, hra⟩ := hw₂ _ hw'
        refine ⟨by simp [wsOf, writeOf] at hw ⊢; exact hw, fun y hy hy5 sp' he => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simp at he
        · exact hra y hy hy5 sp' he

/-- One event pulled up. -/
theorem pull_run (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (up : Option (Event B))
    (h : Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC s = ok (up, s')) :
    Run (RS aR aM cB hH kK cC) s
      [(4, { now := 0#u64, ev := .Closed, cmd := .Close, did := false, up := up, down := none }, s')] s' :=
  .cons h (.nil _)

end Http1EngineOverPipe
