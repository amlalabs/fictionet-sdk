import TcpEngineSpec.ShellLaws

/-!
The machine against the public relation (Fable's completion plan,
"Decision 1: the domain").

`shell_sound`: every machine step is a run of the public relation under the
machine's own choice (`ChoiceRun`), with no hypothesis beyond `Inv`. The run
is stated, not hidden: every input of it is a tick or an event (never a
drain), every observation is `.none`, every event and every timer poll uses
`s.choice`, a tick never takes the spec's `TimerAdvance.blocked`, and the
events that are not the engine's own work (`Event.isOwn`: poll, dispatch,
deliver, finishBatch) are exactly the step's inputs, in order, each with an
ISS drawn from `src` (the `freshIss` premise of each event).

`shell_clock`: every step leaves the engine's clock at its target (the
caller's time, clamped into the domain), or a timer was due by then with no
work room and the clock did not move.

Each poll of the clock part is a tick (`TimerAdvance.service`), a clock
part that moves past no deadline is a tick (`TimerAdvance.done`), and a
stalled timer is no step at all; each input, the end of a batch, each send
and each delivery is an event whose result fits (the room lemmas).
-/

namespace TcpSpec

open Machines Aeneas.Std

/-! ## Runs under one choice -/

/-- The engine's own work: a timer poll, a send, a delivery, the end of a
batch. Every other event is an input someone gave. -/
def Event.isOwn : Event → Bool
  | .poll | .dispatch _ | .deliver | .finishBatch => true
  | _ => false

/-- The input given to the engine by a neighbor that an `Input` carries:
an event that is not the engine's own work. Ticks and drains carry none. -/
def Input.taken : Input → Option Event
  | .event e => if e.isOwn then none else some e
  | _ => none

theorem Below.event_notOwn (x : Below) (iss : Int) : (x.event iss).isOwn = false := by
  cases x <;> rfl

theorem Command.event_notOwn (x : Command) (iss : Int) : (x.event iss).isOwn = false := by
  cases x <;> rfl

/-- One step of the public relation under the choice `c`: an event taken
at the engine's clock with `c` whose result fits; a tick past no deadline;
or a tick that polls the earliest due timer with `c`. No drain, and never
the spec's blocked tick. -/
inductive ChoiceStep (src : IssSource) (c : Choice) : Engine → Input → Engine → Prop
  | event {s : Engine} {e : Event} (allowed : Allowed s.tcb c)
      (iss : e.freshIss (src.forPair s.pair) s.tcb.now)
      (batch : (s.tcb.batchPending = false ∨ ∃ a iss, e = .segment a iss) ∨ e = .finishBatch)
      (fits : (enqueue s (step s.tcb c s.tcb.now e)).Fits) :
      ChoiceStep src c s (.event e) (enqueue s (step s.tcb c s.tcb.now e))
  | rest {s : Engine} {ms : Nat} (batch : s.tcb.batchPending = false)
      (clear : ∀ d ∈ deadlines s.tcb, s.tcb.now + ms < d) :
      ChoiceStep src c s (.tick ms) { s with tcb := advance s.tcb (s.tcb.now + ms) }
  | poll {s : Engine} {ms d : Nat} (batch : s.tcb.batchPending = false)
      (earliest : nextDeadline s.tcb = some d) (due : d ≤ s.tcb.now + ms)
      (allowed : Allowed s.tcb c)
      (fits : (enqueue s (step s.tcb c (s.tcb.now + ms) .poll)).Fits) :
      ChoiceStep src c s (.tick ms) (enqueue s (step s.tcb c (s.tcb.now + ms) .poll))

/-- A step under a choice is a step of the public relation that observes
nothing. -/
theorem ChoiceStep.engineStep {src : IssSource} {c : Choice} {s s' : Engine} {i : Input}
    (h : ChoiceStep src c s i s') : EngineStep src s i .none s' := by
  cases h with
  | event allowed iss batch fits => exact .event s _ c allowed iss batch fits
  | rest batch clear => exact .tick s _ _ batch (.done s _ (Nat.le_add_right _ _) clear)
  | poll batch earliest due allowed fits =>
    exact .tick s _ _ batch (.service s _ _ _ c earliest
      (Nat.max_le.mpr ⟨Nat.le_add_right _ _, due⟩) allowed rfl fits)

/-- A step under a choice is a tick or an event, never a drain. -/
theorem ChoiceStep.input {src : IssSource} {c : Choice} {s s' : Engine} {i : Input}
    (h : ChoiceStep src c s i s') : (∃ ms, i = .tick ms) ∨ ∃ e, i = .event e := by
  cases h with
  | event => exact Or.inr ⟨_, rfl⟩
  | rest => exact Or.inl ⟨_, rfl⟩
  | poll => exact Or.inl ⟨_, rfl⟩

/-- A run of steps under the choice `c`. -/
inductive ChoiceRun (src : IssSource) (c : Choice) : Engine → List Input → Engine → Prop
  | nil (s : Engine) : ChoiceRun src c s [] s
  | cons {s s₁ s' : Engine} {i : Input} {is : List Input} (head : ChoiceStep src c s i s₁)
      (tail : ChoiceRun src c s₁ is s') : ChoiceRun src c s (i :: is) s'

theorem ChoiceRun.append {src : IssSource} {c : Choice} {a b d : Engine} {is js : List Input}
    (h₁ : ChoiceRun src c a is b) (h₂ : ChoiceRun src c b js d) :
    ChoiceRun src c a (is ++ js) d := by
  induction h₁ with
  | nil => exact h₂
  | cons head _ ih => exact .cons head (ih h₂)

/-- A run under a choice is a run of the public relation in which every
observation is `.none`. -/
theorem ChoiceRun.steps {src : IssSource} {c : Choice} {s s' : Engine} {is : List Input}
    (h : ChoiceRun src c s is s') : Steps src s is (is.map fun _ => Observation.none) s' := by
  induction h with
  | nil s => exact .nil s
  | cons head _ ih => exact .cons head.engineStep ih

/-- Every input of a run under a choice is a tick or an event. -/
theorem ChoiceRun.inputs {src : IssSource} {c : Choice} {s s' : Engine} {is : List Input}
    (h : ChoiceRun src c s is s') : ∀ i ∈ is, (∃ ms, i = .tick ms) ∨ ∃ e, i = .event e := by
  induction h with
  | nil => intro i hi; cases hi
  | cons head _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact head.input
    · exact ih i hi

/-! ## Each part of a step is such a run -/

/-- A run under `c` from `s` to `s'` whose inputs from neighbors are
`taken`, in order. -/
def Reaches (src : IssSource) (c : Choice) (s s' : Engine) (taken : List Event) : Prop :=
  ∃ is, ChoiceRun src c s is s' ∧ is.filterMap Input.taken = taken

theorem Reaches.refl (src : IssSource) (c : Choice) (s : Engine) : Reaches src c s s [] :=
  ⟨[], .nil s, rfl⟩

theorem Reaches.trans {src : IssSource} {c : Choice} {a b d : Engine} {t₁ t₂ : List Event}
    (h₁ : Reaches src c a b t₁) (h₂ : Reaches src c b d t₂) : Reaches src c a d (t₁ ++ t₂) := by
  obtain ⟨is, r₁, rfl⟩ := h₁
  obtain ⟨js, r₂, rfl⟩ := h₂
  exact ⟨is ++ js, r₁.append r₂, List.filterMap_append⟩

/-- A step of the engine's own work takes nothing from a neighbor. -/
theorem Reaches.own {src : IssSource} {c : Choice} {s s' : Engine} {e : Event}
    (h : ChoiceStep src c s (.event e) s') (own : e.isOwn = true) : Reaches src c s s' [] :=
  ⟨[.event e], .cons h (.nil _), by simp [Input.taken, own]⟩

/-- A tick takes nothing from a neighbor. -/
theorem Reaches.tick {src : IssSource} {c : Choice} {s s' : Engine} {ms : Nat}
    (h : ChoiceStep src c s (.tick ms) s') : Reaches src c s s' [] :=
  ⟨[.tick ms], .cons h (.nil _), rfl⟩

/-- A step of an input takes that input. -/
theorem Reaches.input {src : IssSource} {c : Choice} {s s' : Engine} {e : Event}
    (h : ChoiceStep src c s (.event e) s') (own : e.isOwn = false) : Reaches src c s s' [e] :=
  ⟨[.event e], .cons h (.nil _), by simp [Input.taken, own]⟩

/-- An event the engine takes at its own clock, with no batch pending or as
the end of one, whose result fits, is a step under the machine's choice. -/
theorem Mid.event {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice} {e : Engine}
    (h : Mid P L c e) (ev : Event) (iss : ev.freshIss (src.forPair e.pair) e.tcb.now)
    (batch : (e.tcb.batchPending = false ∨ ∃ a iss, ev = .segment a iss) ∨ ev = .finishBatch)
    (fits : (enqueue e (step e.tcb c e.tcb.now ev)).Fits) :
    ChoiceStep src c e (.event ev) (enqueue e (step e.tcb c e.tcb.now ev)) :=
  .event h.allowed iss batch fits

/-- The clock part, from a clock at or before its target, is a run of
ticks under the machine's choice. -/
theorem Clock.sound {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice} {n : Nat}
    {e e' : Engine} {target : Tick} {did : Bool} (clock : Clock engineReserve c n e target did e')
    (off : c.reopenTimeWait = false) (h : Mid P L c e) (clear : e.tcb.Clear) (st : EStamp e)
    (forward : e.tcb.now ≤ target) : Reaches src c e e' [] := by
  induction clock with
  | @rest n s target far =>
    obtain ⟨ms, rfl⟩ : ∃ ms, target = s.tcb.now + ms :=
      ⟨target - s.tcb.now, (Nat.add_sub_cancel' forward).symm⟩
    exact Reaches.tick (.rest clear.1 far)
  | stall _ _ _ => exact Reaches.refl src c _
  | @service n s target d did s' earliest due room more ih =>
    obtain ⟨m, c'⟩ := h.own off clear target .poll (Or.inl rfl) room st
    have next : (enqueue s (step s.tcb c target .poll)).tcb.now = target := by
      rw [enqueue_step_now]
      exact Nat.max_eq_right forward
    have fits := work_fits s c target .poll h.clear (Or.inl rfl) room
    have rest := ih m c' (st.queue m.fits) (Nat.le_of_eq next)
    obtain ⟨ms, rfl⟩ : ∃ ms, target = s.tcb.now + ms :=
      ⟨target - s.tcb.now, (Nat.add_sub_cancel' forward).symm⟩
    exact (Reaches.tick (.poll clear.1 earliest due h.allowed fits)).trans rest
  | out => exact Reaches.refl src c _

/-- One input from IP: the end of a pending batch (own work), then the
input with an ISS from `src`. -/
theorem TakeBelow.sound {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {x : Below} (take : TakeBelow src c a x a') (off : c.reopenTimeWait = false)
    (h : Mid P L c a) (room : a.Free engineReserve.ip engineReserve.user) :
    ∃ iss, Reaches src c a a' [x.event iss] := by
  have fits := takeBelow_fits src c a a' x h.clear off room take
  obtain ⟨iss, fresh, -, rfl⟩ := take
  refine ⟨iss, ?_⟩
  split
  · rename_i first
    simp only [first, ↓reduceIte] at fits
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at first
    obtain ⟨m, clear⟩ := h.endBatch off
    have ended := Reaches.own (src := src)
      (h.event .finishBatch trivial (Or.inr rfl) (finishBatch_fits a c h.fits)) rfl
    have pair := (enqueue_queues a (step a.tcb c a.tcb.now .finishBatch)).1
    have now := enqueue_step_same a c .finishBatch
    have fresh' : (x.event iss).freshIss
        (src.forPair (enqueue a (step a.tcb c a.tcb.now .finishBatch)).pair)
        (enqueue a (step a.tcb c a.tcb.now .finishBatch)).tcb.now := by
      rw [pair, now]
      exact fresh
    exact ended.trans (Reaches.input (m.event (x.event iss) fresh' (Or.inl (Or.inl clear.1)) fits)
      (x.event_notOwn iss))
  · rename_i first
    have fits' : (enqueue a (step a.tcb c a.tcb.now (x.event iss))).Fits := by
      simpa [first] using fits
    refine Reaches.input (h.event (x.event iss) fresh (Or.inl ?_) fits') (x.event_notOwn iss)
    cases seg : x.isSegment with
    | true =>
      cases x with
      | segment arr => exact Or.inr ⟨arr, iss, rfl⟩
      | _ => simp [Below.isSegment] at seg
    | false =>
      left
      cases b : a.tcb.batchPending
      · rfl
      · simp [b, seg] at first

/-- One command, with an ISS from `src`. -/
theorem TakeAbove.sound {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {x : Command} (take : TakeAbove src c a x a') (h : Mid P L c a)
    (clear : a.tcb.Clear) (room : a.Free engineReserve.ip engineReserve.user) :
    ∃ iss, Reaches src c a a' [x.event iss] := by
  obtain ⟨iss, fresh, -, rfl⟩ := take
  exact ⟨iss, Reaches.input (h.event (x.event iss) fresh (Or.inl (Or.inl clear.1))
    (room_fits a c _ h.clear room)) (x.event_notOwn iss)⟩

/-- `taken` is `xs`, in order, each with some ISS. -/
def Drawn {X : Type} (ev : X → Int → Event) (xs : List X) (taken : List Event) : Prop :=
  List.Forall₂ (fun x e => ∃ iss, e = ev x iss) xs taken

theorem Takes.soundBelow {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {xs : List Below} (takes : Takes engineReserve (TakeBelow src c) a xs a')
    (off : c.reopenTimeWait = false) (h : Mid P L c a) (st : EStamp a) :
    ∃ taken, Reaches src c a a' taken ∧ Drawn (fun x iss => x.event iss) xs taken := by
  induction takes with
  | nil => exact ⟨[], Reaches.refl src c _, .nil⟩
  | cons room take _ ih =>
    obtain ⟨iss, r⟩ := take.sound off h room.2.free
    have near := (Engine.within_of_live room.1).mono (show 0 ≤ 2 by norm_num)
    have words := (Engine.wordsWithin_of_live room.1 h.carried).mono (show 0 ≤ 2 by norm_num)
    obtain ⟨taken, r', drawn⟩ := ih (take.mid off h near words room.2.free st)
      (take.stamp off h room.2.free st)
    exact ⟨_ :: taken, r.trans r', .cons ⟨iss, rfl⟩ drawn⟩

theorem Takes.soundAbove {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {a a' : Engine} {ws : List Command} (takes : Takes engineReserve (TakeAbove src c) a ws a')
    (off : c.reopenTimeWait = false) (h : Mid P L c a) (clear : a.tcb.Clear) (st : EStamp a) :
    ∃ taken, Reaches src c a a' taken ∧ Drawn (fun x iss => x.event iss) ws taken := by
  induction takes with
  | nil => exact ⟨[], Reaches.refl src c _, .nil⟩
  | cons room take _ ih =>
    obtain ⟨iss, r⟩ := take.sound h clear room.2.free
    have near := (Engine.within_of_live room.1).mono (show 0 ≤ 2 by norm_num)
    have words := (Engine.wordsWithin_of_live room.1 h.carried).mono (show 0 ≤ 2 by norm_num)
    obtain ⟨m, c'⟩ := take.mid off h clear near words room.2.free st
    obtain ⟨taken, r', drawn⟩ := ih m c' (take.stamp h room.2.free st)
    exact ⟨_ :: taken, r.trans r', .cons ⟨iss, rfl⟩ drawn⟩

theorem Sends.sound {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice} {e e' : Engine}
    (sends : Sends engineReserve c e e') (off : c.reopenTimeWait = false) (h : Mid P L c e)
    (clear : e.tcb.Clear) (st : EStamp e) : Reaches src c e e' [] := by
  induction sends with
  | stop _ => exact Reaches.refl src c _
  | @grew s s2 room _ _ _ ih =>
    obtain ⟨m, c'⟩ := h.own off clear s.tcb.now (.dispatch (ownCount s.tcb c))
      (Or.inr (Or.inl ⟨_, rfl⟩)) room st
    exact (Reaches.own (h.event (.dispatch (ownCount s.tcb c)) trivial (Or.inl (Or.inl clear.1))
      (work_fits s c _ _ h.clear (Or.inr (Or.inl ⟨_, rfl⟩)) room)) rfl).trans
        (ih m c' (st.queue m.fits))
  | @flat s room _ _ =>
    exact Reaches.own (h.event _ trivial (Or.inl (Or.inl clear.1))
      (work_fits s c _ _ h.clear (Or.inr (Or.inl ⟨_, rfl⟩)) room)) rfl

theorem Delivers.sound {src : IssSource} {P : SocketPair} {L : UInt64} {c : Choice}
    {e e' : Engine} (delivers : Delivers engineReserve c e e') (off : c.reopenTimeWait = false)
    (h : Mid P L c e) (clear : e.tcb.Clear) (st : EStamp e) : Reaches src c e e' [] := by
  induction delivers with
  | stop _ => exact Reaches.refl src c _
  | @deliver s s2 _ room _ ih =>
    obtain ⟨m, c'⟩ := h.own off clear s.tcb.now .deliver (Or.inr (Or.inr rfl)) room st
    exact (Reaches.own (h.event .deliver trivial (Or.inl (Or.inl clear.1))
      (work_fits s c _ _ h.clear (Or.inr (Or.inr rfl)) room)) rfl).trans
        (ih m c' (st.queue m.fits))

theorem Settle.sound {src : IssSource} {P : SocketPair} {L : UInt64} {s s' : Shell}
    (settle : Settle engineReserve s s') (off : s.choice.reopenTimeWait = false)
    (h : Mid P L s.choice s.engine) (st : EStamp s.engine) :
    Reaches src s.choice s.engine s'.engine [] := by
  obtain ⟨e₂, e₃, sends, delivers, engine, -, -, -⟩ := settle
  have first : Reaches src s.choice s.engine (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) [] ∧ (Mid P L s.choice (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) ∧ (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine).tcb.Clear) ∧ EStamp (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) := by
    split
    · have m := h.endBatch off
      exact ⟨Reaches.own (h.event _ trivial (Or.inr rfl) (finishBatch_fits _ _ h.fits)) rfl,
        m, st.queue m.1.fits⟩
    · rename_i b
      exact ⟨Reaches.refl src _ _, ⟨h, h.batched.clear (by simpa using b)⟩, st⟩
  generalize (if s.engine.tcb.batchPending = true then
      enqueue s.engine (step s.engine.tcb s.choice s.engine.tcb.now .finishBatch)
      else s.engine) = e₁ at sends first
  obtain ⟨r₁, ⟨m₁, c₁⟩, st₁⟩ := first
  have second : Reaches src s.choice s.engine e₂ [] ∧ (Mid P L s.choice e₂ ∧ e₂.tcb.Clear) ∧
      EStamp e₂ := by
    split at sends
    · rw [sends]
      exact ⟨r₁, ⟨m₁, c₁⟩, st₁⟩
    · have k := sends.mid off m₁ c₁ st₁
      exact ⟨r₁.trans (sends.sound off m₁ c₁ st₁), k.1, k.2⟩
  rw [engine]
  exact second.1.trans (delivers.sound off second.2.1.1 second.2.1.2 second.2.2)

/-- A step is a run under the machine's choice whose inputs from neighbors
are the step's inputs, given that taking a nonempty list of inputs, the
first with room for one input, is such a run. -/
theorem StepWith.sound {X : Type} {src : IssSource} {room : Shell → Prop}
    {T : Engine → X → Engine → Prop} {ev : X → Int → Event} {P : SocketPair} {L : UInt64}
    {s s₁ : Shell} {now : U64} {xs : List X} {did : Bool}
    (h : StepWith engineReserve room T s now xs did s₁)
    (off : s.choice.reopenTimeWait = false) (mid : Mid P L s.choice s.engine)
    (clear : s.engine.tcb.Clear) (st : EStamp s.engine) (inside : s.engine.tcb.now < horizon)
    (roomOf : room s → ¬ s.engine.Spent ∧ s.engine.Room engineReserve)
    (takes : ∀ {e₁ e₂ : Engine} {x : X} {rest : List X}, Mid P L s.choice e₁ → e₁.tcb.Clear →
      e₁.tcb.Within 2 → e₁.tcb.WordsWithin 2 → e₁.Free engineReserve.ip engineReserve.user →
      EStamp e₁ → (∃ m, T e₁ x m ∧ Takes engineReserve T m rest e₂) →
      (∃ taken, Reaches src s.choice e₁ e₂ taken ∧ Drawn ev (x :: rest) taken) ∧
        Mid P L s.choice e₂ ∧ EStamp e₂) :
    ∃ taken, Reaches src s.choice s.engine s₁.engine taken ∧ Drawn ev xs taken := by
  obtain ⟨ticked, e₁, e₂, clock, taken, yes, no⟩ := h
  obtain ⟨m₁, c₁⟩ := clock.mid off mid clear st
  have st₁ := clock.stamp off mid clear st
  have r₁ := clock.sound (src := src) off mid clear st (le_target now.val inside)
  have r₂ : (∃ taken, Reaches src s.choice s.engine e₂ taken ∧ Drawn ev xs taken) ∧
      Mid P L s.choice e₂ ∧ EStamp e₂ := by
    cases xs with
    | nil =>
      simp only at taken
      rw [taken]
      exact ⟨⟨[], r₁, .nil⟩, m₁, st₁⟩
    | cons x rest =>
      obtain ⟨r, more⟩ := taken
      have near := (clock.within off mid clear st
        ((Engine.within_of_live (roomOf r).1).mono (by norm_num))).mono (show 1 ≤ 2 by norm_num)
      have words := (clock.words off mid clear st
        ((Engine.wordsWithin_of_live (roomOf r).1 mid.carried).mono (by norm_num))).mono
          (show 1 ≤ 2 by norm_num)
      obtain ⟨⟨t, r', drawn⟩, m', st'⟩ := takes m₁ c₁ near words
        (clock_keeps_room mid.clear off (roomOf r).2 clock) st₁ more
      exact ⟨⟨t, r₁.trans r', drawn⟩, m', st'⟩
  obtain ⟨⟨t, r, drawn⟩, m₂, st₂⟩ := r₂
  by_cases ran : ticked = true ∨ xs ≠ [] ∨ (s.owed = true ∧ e₂.WorkRoom engineReserve)
  · refine ⟨t ++ [], r.trans (((yes ran).2).sound off m₂ st₂), ?_⟩
    rw [List.append_nil]
    exact drawn
  · obtain ⟨-, rfl⟩ := no ran
    exact ⟨t, r, drawn⟩

/-- Every machine step from IP is a run of the public relation under the
machine's choice (no drain, no blocked tick, every observation `.none`; see
`ChoiceRun.steps` and `ChoiceRun.inputs`) whose events from neighbors are
the step's inputs `xs`, in order, each with an ISS drawn from `src`. No
hypothesis beyond the invariant. -/
theorem shell_sound {src : IssSource} {start s s' : Shell} {now : U64} {xs : List Below}
    {did : Bool} (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeBelow s now xs did s') :
    ∃ inputs, ChoiceRun src s.choice s.engine inputs s'.engine ∧
      List.Forall₂ (fun x e => ∃ iss, e = x.event iss) xs (inputs.filterMap Input.taken) := by
  obtain ⟨s₁, step, rfl⟩ := h
  obtain ⟨mid, clear, off⟩ := inv_mid inv
  obtain ⟨_, ⟨inputs, run, rfl⟩, drawn⟩ :=
    step.sound (ev := fun x iss => x.event iss) off mid clear (inv_stamp inv)
      inv.2.2.2.2.2.2.2.2.1 (fun r => r)
      (fun m₁ _ near words free st ⟨_, take, more⟩ =>
        have m := take.mid off m₁ near words free st
        have st' := take.stamp off m₁ free st
        ⟨by
          obtain ⟨iss, r⟩ := take.sound off m₁ free
          obtain ⟨t, r', d⟩ := more.soundBelow off m st'
          exact ⟨_ :: t, r.trans r', .cons ⟨iss, rfl⟩ d⟩,
        more.midBelow off m st'⟩)
  exact ⟨inputs, run, drawn⟩

/-- The same for commands. -/
theorem shell_sound_above {src : IssSource} {start s s' : Shell} {now : U64} {ws : List Command}
    {did : Bool} (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeAbove s now ws did s') :
    ∃ inputs, ChoiceRun src s.choice s.engine inputs s'.engine ∧
      List.Forall₂ (fun x e => ∃ iss, e = x.event iss) ws (inputs.filterMap Input.taken) := by
  obtain ⟨s₁, step, rfl⟩ := h
  obtain ⟨mid, clear, off⟩ := inv_mid inv
  obtain ⟨_, ⟨inputs, run, rfl⟩, drawn⟩ :=
    step.sound (ev := fun x iss => x.event iss) off mid clear (inv_stamp inv)
      inv.2.2.2.2.2.2.2.2.1 (fun r => ⟨r.1, r.2.2⟩)
      (fun m₁ c₁ near words free st ⟨_, take, more⟩ =>
        have m := take.mid off m₁ c₁ near words free st
        have st' := take.stamp m₁ free st
        have k := more.midAbove off m.1 m.2 st'
        ⟨by
          obtain ⟨iss, r⟩ := take.sound m₁ c₁ free
          obtain ⟨t, r', d⟩ := more.soundAbove off m.1 m.2 st'
          exact ⟨_ :: t, r.trans r', .cons ⟨iss, rfl⟩ d⟩,
        k.1.1, k.2⟩)
  exact ⟨inputs, run, drawn⟩

/-- The plan's form of `shell_sound`: a run of the public relation. -/
theorem shell_steps {src : IssSource} {start s s' : Shell} {now : U64} {xs : List Below}
    {did : Bool} (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeBelow s now xs did s') :
    ∃ inputs, Steps src s.engine inputs (inputs.map fun _ => Observation.none) s'.engine := by
  obtain ⟨inputs, run, -⟩ := shell_sound inv h
  exact ⟨inputs, run.steps⟩

/-- The same for commands. -/
theorem shell_steps_above {src : IssSource} {start s s' : Shell} {now : U64} {ws : List Command}
    {did : Bool} (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeAbove s now ws did s') :
    ∃ inputs, Steps src s.engine inputs (inputs.map fun _ => Observation.none) s'.engine := by
  obtain ⟨inputs, run, -⟩ := shell_sound_above inv h
  exact ⟨inputs, run.steps⟩

/-! ## The clock follows the caller -/

/-- A clock part that starts at its target stays there. -/
theorem Clock.stays {k : Reserve} {c : Choice} {n : Nat} {s e : Engine} {target : Tick}
    {did : Bool} (h : Clock k c n s target did e) (at_ : s.tcb.now = target) :
    e.tcb.now = target := by
  induction h with
  | rest _ =>
    show max _ _ = _
    rw [at_, Nat.max_self]
  | stall _ _ _ => exact at_
  | service _ _ _ _ ih =>
    apply ih
    rw [enqueue_step_now, at_, Nat.max_self]
  | out => exact at_

/-- With at least one poll, the clock part reaches its target unless the
first due timer had no room. -/
theorem Clock.reaches {k : Reserve} {c : Choice} {n : Nat} {s e : Engine} {target : Tick}
    {did : Bool} (h : Clock k c n s target did e) (polls : 0 < n) (forward : s.tcb.now ≤ target) :
    e.tcb.now = target ∨
      (∃ d, nextDeadline s.tcb = some d ∧ d ≤ target ∧ ¬ s.WorkRoom k ∧ e = s) := by
  cases h with
  | rest _ =>
    left
    exact Nat.max_eq_right forward
  | stall earliest due full => exact Or.inr ⟨_, earliest, due, full, rfl⟩
  | service _ _ _ more =>
    left
    apply more.stays
    rw [enqueue_step_now]
    exact Nat.max_eq_right forward
  | out => omega

/-- A step leaves the engine's clock at its target (the caller's time,
never behind the clock, never past the domain), unless a timer was due by
then with no room for the engine's own work; then the clock did not move. -/
theorem StepWith.clock {X : Type} {k : Reserve} {room : Shell → Prop}
    {T : Engine → X → Engine → Prop} (keep : ∀ a x a', T a x a' → a'.tcb.now = a.tcb.now)
    (polls : 0 < k.polls) {s s' : Shell} {now : U64} {xs : List X} {did : Bool}
    (h : StepWith k room T s now xs did s') (inside : s.engine.tcb.now < horizon) :
    s'.engine.tcb.now = target s.engine.tcb.now now.val ∨
      ∃ d, nextDeadline s.engine.tcb = some d ∧ d ≤ target s.engine.tcb.now now.val ∧
        ¬ s.engine.WorkRoom k ∧ s'.engine.tcb.now = s.engine.tcb.now := by
  obtain ⟨ticked, e₁, e₂, clock, taken, yes, no⟩ := h
  have same : s'.engine.tcb.now = e₁.tcb.now := by
    have m : e₂.tcb.now = e₁.tcb.now := by
      cases xs with
      | nil =>
        simp only at taken
        rw [taken]
      | cons x rest =>
        obtain ⟨-, m, take, more⟩ := taken
        rw [more.now keep, keep _ _ _ take]
    by_cases ran : ticked = true ∨ xs ≠ [] ∨ (s.owed = true ∧ e₂.WorkRoom k)
    · rw [((yes ran).2).now]
      exact m
    · obtain ⟨-, rfl⟩ := no ran
      exact m
  rcases clock.reaches polls (le_target now.val inside) with reached | ⟨d, next, due, full, rfl⟩
  · left
    rw [same, reached]
  · exact Or.inr ⟨d, next, due, full, same⟩

/-- `shell_clock`: every step from IP, at any time the caller gives, leaves
the engine's clock at the step's target, or a due timer was waiting for
room and the clock stayed where it was. -/
theorem shell_clock {src : IssSource} {k : Reserve} {start s s' : Shell} {now : U64}
    {xs : List Below} {did : Bool} (polls : 0 < k.polls) (inv : (shell src k start).Inv s)
    (h : (shell src k start).takeBelow s now xs did s') :
    s'.engine.tcb.now = target s.engine.tcb.now now.val ∨
      ∃ d, nextDeadline s.engine.tcb = some d ∧ d ≤ target s.engine.tcb.now now.val ∧
        ¬ s.engine.WorkRoom k ∧ s'.engine.tcb.now = s.engine.tcb.now := by
  obtain ⟨s₁, step, rfl⟩ := h
  exact step.clock (fun _ _ _ take => take.now) polls inv.2.2.2.2.2.2.2.2.1

/-- The same for commands. -/
theorem shell_clock_above {src : IssSource} {k : Reserve} {start s s' : Shell} {now : U64}
    {ws : List Command} {did : Bool} (polls : 0 < k.polls) (inv : (shell src k start).Inv s)
    (h : (shell src k start).takeAbove s now ws did s') :
    s'.engine.tcb.now = target s.engine.tcb.now now.val ∨
      ∃ d, nextDeadline s.engine.tcb = some d ∧ d ≤ target s.engine.tcb.now now.val ∧
        ¬ s.engine.WorkRoom k ∧ s'.engine.tcb.now = s.engine.tcb.now := by
  obtain ⟨s₁, step, rfl⟩ := h
  exact step.clock (fun _ _ _ take => take.now) polls inv.2.2.2.2.2.2.2.2.1

/-- For a caller's time inside the domain, the target is the later of the
two clocks. -/
theorem clock_inside {k : Reserve} {s s' : Shell} {now : U64} (inside : s.engine.tcb.now < horizon)
    (caller : now.val < horizon)
    (h : s'.engine.tcb.now = target s.engine.tcb.now now.val ∨
      ∃ d, nextDeadline s.engine.tcb = some d ∧ d ≤ target s.engine.tcb.now now.val ∧
        ¬ s.engine.WorkRoom k ∧ s'.engine.tcb.now = s.engine.tcb.now) :
    s'.engine.tcb.now = max s.engine.tcb.now now.val ∨
      ∃ d, nextDeadline s.engine.tcb = some d ∧ d ≤ now.val ∧ ¬ s.engine.WorkRoom k := by
  rw [target_eq inside caller] at h
  rcases h with reached | ⟨d, next, due, full, stayed⟩
  · exact Or.inl reached
  · by_cases early : now.val ≤ s.engine.tcb.now
    · left
      rw [stayed, Nat.max_eq_left early]
    · right
      rw [Nat.max_eq_right (Nat.le_of_not_le early)] at due
      exact ⟨d, next, due, full⟩

/-- `shell_clock` for a caller's time inside the domain: the clock ends at
the later of the two, unless a due timer by the caller's time had no room. -/
theorem shell_clock_inside {src : IssSource} {k : Reserve} {start s s' : Shell} {now : U64}
    {xs : List Below} {did : Bool} (polls : 0 < k.polls) (inv : (shell src k start).Inv s)
    (h : (shell src k start).takeBelow s now xs did s') (caller : now.val < horizon) :
    s'.engine.tcb.now = max s.engine.tcb.now now.val ∨
      ∃ d, nextDeadline s.engine.tcb = some d ∧ d ≤ now.val ∧ ¬ s.engine.WorkRoom k :=
  clock_inside inv.2.2.2.2.2.2.2.2.1 caller (shell_clock polls inv h)

/-- The same for commands. -/
theorem shell_clock_above_inside {src : IssSource} {k : Reserve} {start s s' : Shell} {now : U64}
    {ws : List Command} {did : Bool} (polls : 0 < k.polls) (inv : (shell src k start).Inv s)
    (h : (shell src k start).takeAbove s now ws did s') (caller : now.val < horizon) :
    s'.engine.tcb.now = max s.engine.tcb.now now.val ∨
      ∃ d, nextDeadline s.engine.tcb = some d ∧ d ≤ now.val ∧ ¬ s.engine.WorkRoom k :=
  clock_inside inv.2.2.2.2.2.2.2.2.1 caller (shell_clock_above polls inv h)

#print axioms shell_sound
#print axioms shell_sound_above
#print axioms shell_clock
#print axioms shell_clock_above

end TcpSpec
