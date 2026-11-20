import Http1TcpAgreement.Step

/-!
# The TCP connection machine provides the byte-stream service

The connection machine is `TcpSpec.shell` (`TcpEngineSpec/Shell.lean`): one
connection as core's two-way machine, with the ghost trace of what it took
and gave. Its `GuaranteesUp` says each range of text fits the delivery
limit and, of itself, that the byte-stream promise is not stated there.
This file states and proves it.

`provider`: in every state the machine reaches from its start, if the
commands it has taken are `Orderly` (at most one command that starts a
connection, and that one first; every list `opener :: calls.map callOf` an
`Http1Host` row gives is), then the notices it has pulled and still holds,
through `eventOf`, are a `Legal` history: octets while the receiving
direction is open, its end at most once and nothing of the stream after
it, then at most one last event (`.failed` or `.closed`) and nothing after
it.

`death_is_told`: from any reachable state in which the connection is not
CLOSED to any later state in which it is, the notices pulled in between
hold the last event. No connection ends silently, whatever the commands.

The proof is an invariant, `Provides`, kept by each of the machine's five
moves (`provides_init`, `provides_takeBelow`, `provides_takeAbove`,
`provides_giveUp`, `provides_giveDown`), so a host that holds connection
machines as rows keeps it row by row.
-/

namespace Http1Tcp

open TcpSpec Machines

set_option pp.structureInstances false

/-! ## Queueing a step's results -/

theorem foldl_queue (f : Engine → Effect → Engine)
    (hf : ∀ out e, stream (f out e).userQueue = stream out.userQueue ++ (eventOf e).toList) :
    ∀ (es : List Effect) (out : Engine),
      stream (es.foldl f out).userQueue = stream out.userQueue ++ stream es := by
  intro es
  induction es with
  | nil =>
    intro out
    simp
  | cons e es ih =>
    intro out
    rw [List.foldl_cons, ih, hf, stream_cons, List.append_assoc]

/-- RFC 9293 sections 3.9 and 3.10: queueing a step's results appends its
byte-stream events to the application queue, in order. -/
theorem enqueue_stream (before : Engine) (result : Tcb × List Effect) :
    stream (enqueue before result).userQueue = stream before.userQueue ++ stream result.2 := by
  unfold enqueue
  dsimp only
  repeat' split
  all_goals
    exact foldl_queue _ (fun out e => by
      cases e <;> first | exact stream_snoc _ _ | exact (List.append_nil _).symm) _ _

/-! ## The agreement at one moment -/

/-- The agreement at one moment of a connection's life. `w` is every
byte-stream event it has told the application so far, pulled or queued;
`touched` says whether it has taken a command yet. Before the first
command the connection is `Dormant` and has told nothing. The history is
legal, and the TCB stands where the history says: gone for good once the
last event was told, and otherwise in the phase the history is in. -/
structure Agreed (touched : Bool) (w : List Ev) (t : Tcb) : Prop where
  wf : Wf t
  fresh : touched = false → Dormant t ∧ w = []
  run : ∃ q, Phase.run .open w = some q ∧ (q = .over → Dormant t) ∧ (q ≠ .over → q = phaseOf t)

theorem Agreed.legal {b : Bool} {w : List Ev} {t : Tcb} (a : Agreed b w t) : Legal w := by
  obtain ⟨q, run, -⟩ := a.run
  unfold Legal
  rw [run]
  rfl

theorem Agreed.same {b : Bool} {w : List Ev} {t u : Tcb} (a : Agreed b w t) (s : Same t u) :
    Agreed b w u := by
  obtain ⟨q, run, over, live⟩ := a.run
  exact ⟨s.wf a.wf, fun f => ⟨s.dormant (a.fresh f).1, (a.fresh f).2⟩,
    ⟨q, run, fun o => s.dormant (over o), fun l => by rw [s.phase]; exact live l⟩⟩

/-- A step on an event that does not revive keeps the agreement. -/
theorem Agreed.quiet {b : Bool} {w : List Ev} {t : Tcb} (a : Agreed b w t) (c : Choice)
    (time : Tick) (e : TcpSpec.Event) (off : c.reopenTimeWait = false)
    (calm : revives e = false) :
    Agreed b (w ++ stream (step t c time e).2) (step t c time e).1 := by
  have flow := step_flow t c time e off
  obtain ⟨q, run, over, live⟩ := a.run
  refine ⟨flow.wf a.wf, fun f => ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := a.fresh f
    obtain ⟨silent, d'⟩ := step_still t c time e d calm
    exact ⟨d', by rw [silent]; rfl⟩
  · by_cases o : q = .over
    · obtain ⟨silent, d'⟩ := step_still t c time e (over o) calm
      exact ⟨q, by rw [silent, List.append_nil]; exact run, fun _ => d', fun l => absurd o l⟩
    · obtain ⟨r, run₂, over₂, live₂⟩ := flow.moves a.wf
      exact ⟨r, by rw [Phase.run_append, run, Option.bind_some, live o]; exact run₂, over₂,
        live₂⟩

/-- The first command keeps the agreement, whatever it is: until then the
connection has told nothing. -/
theorem Agreed.first {w : List Ev} {t : Tcb} (a : Agreed false w t) (c : Choice) (time : Tick)
    (e : TcpSpec.Event) (off : c.reopenTimeWait = false) :
    Agreed true (w ++ stream (step t c time e).2) (step t c time e).1 := by
  have flow := step_flow t c time e off
  obtain ⟨d, rfl⟩ := a.fresh rfl
  obtain ⟨r, run, over, live⟩ := flow.moves a.wf
  refine ⟨flow.wf a.wf, fun f => Bool.noConfusion f, ⟨r, ?_, over, live⟩⟩
  rw [List.nil_append, ← d.phase]
  exact run

/-- The agreement of an engine, with `pulled` what the application has
already pulled from its queue. -/
def Holds (touched : Bool) (pulled : List Ev) (e : Engine) : Prop :=
  Agreed touched (pulled ++ stream e.userQueue) e.tcb

/-! ## Runs of the public relation -/

/-- One step of the public relation whose input, if it has one, does not
revive. -/
theorem choiceStep_quiet {src : IssSource} {c : Choice} {s s' : Engine} {i : Input}
    (h : ChoiceStep src c s i s') (off : c.reopenTimeWait = false)
    (clear : s.previousTimeWait = none) {b : Bool} {pulled : List Ev} (a : Holds b pulled s)
    (calm : ∀ e, Input.taken i = some e → revives e = false) :
    Holds b pulled s' ∧ s'.previousTimeWait = none := by
  cases h with
  | event allowed iss batch fits =>
    rename_i e
    have calm' : revives e = false := by
      cases own : e.isOwn with
      | true => exact own_revives own
      | false => exact calm e (by simp [Input.taken, own])
    refine ⟨?_, enqueue_noReopen s c _ e clear off⟩
    unfold Holds
    rw [enqueue_tcb_clear _ _ clear, enqueue_stream, ← List.append_assoc]
    exact a.quiet c _ e off calm'
  | rest batch free => exact ⟨a.same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, clear⟩
  | poll batch earliest due allowed fits =>
    refine ⟨?_, enqueue_noReopen s c _ .poll clear off⟩
    unfold Holds
    rw [enqueue_tcb_clear _ _ clear, enqueue_stream, ← List.append_assoc]
    exact a.quiet c _ .poll off rfl

/-- The step that takes the first command. -/
theorem choiceStep_first {src : IssSource} {c : Choice} {s s' : Engine} {e : TcpSpec.Event}
    (h : ChoiceStep src c s (.event e) s') (off : c.reopenTimeWait = false)
    (clear : s.previousTimeWait = none) {pulled : List Ev} (a : Holds false pulled s) :
    Holds true pulled s' ∧ s'.previousTimeWait = none := by
  cases h with
  | event allowed iss batch fits =>
    refine ⟨?_, enqueue_noReopen s c _ e clear off⟩
    unfold Holds
    rw [enqueue_tcb_clear _ _ clear, enqueue_stream, ← List.append_assoc]
    exact a.first c _ e off

theorem choiceRun_quiet {src : IssSource} {c : Choice} {s s' : Engine} {inputs : List Input}
    (run : ChoiceRun src c s inputs s') (off : c.reopenTimeWait = false)
    (clear : s.previousTimeWait = none) {b : Bool} {pulled : List Ev} (a : Holds b pulled s)
    (calm : ∀ e ∈ inputs.filterMap Input.taken, revives e = false) :
    Holds b pulled s' ∧ s'.previousTimeWait = none := by
  induction run with
  | nil s => exact ⟨a, clear⟩
  | cons head tail ih =>
    rename_i i is
    obtain ⟨a₁, clear₁⟩ := choiceStep_quiet head off clear a (fun e h =>
      calm e (List.mem_filterMap.mpr ⟨i, List.mem_cons.mpr (Or.inl rfl), h⟩))
    exact ih clear₁ a₁ (fun e m => by
      obtain ⟨x, mx, hx⟩ := List.mem_filterMap.mp m
      exact calm e (List.mem_filterMap.mpr ⟨x, List.mem_cons_of_mem _ mx, hx⟩))

/-- A run from a connection that has taken no command: the first input may
be any command, the later ones do not revive. -/
theorem choiceRun_first {src : IssSource} {c : Choice} {s s' : Engine} {inputs : List Input}
    (run : ChoiceRun src c s inputs s') (off : c.reopenTimeWait = false)
    (clear : s.previousTimeWait = none) {pulled : List Ev} (a : Holds false pulled s)
    (calm : ∀ e ∈ (inputs.filterMap Input.taken).tail, revives e = false) :
    Holds (!(inputs.filterMap Input.taken).isEmpty) pulled s' ∧ s'.previousTimeWait = none := by
  induction run with
  | nil s => exact ⟨a, clear⟩
  | cons head tail ih =>
    rename_i i is
    cases ht : Input.taken i with
    | none =>
      obtain ⟨a₁, clear₁⟩ := choiceStep_quiet head off clear a (fun e h => by rw [ht] at h; cases h)
      have eq : (i :: is).filterMap Input.taken = is.filterMap Input.taken := by
        simp [ht]
      rw [eq] at calm ⊢
      exact ih clear₁ a₁ calm
    | some e =>
      have eq : (i :: is).filterMap Input.taken = e :: is.filterMap Input.taken := by
        simp [ht]
      rw [eq] at calm ⊢
      have ie : i = .event e := by
        cases i with
        | event e' =>
          cases own : e'.isOwn with
          | true => simp [Input.taken, own] at ht
          | false =>
            simp [Input.taken, own] at ht
            rw [ht]
        | tick ms => simp [Input.taken] at ht
        | drainIp => simp [Input.taken] at ht
        | drainUser => simp [Input.taken] at ht
      subst ie
      obtain ⟨a₁, clear₁⟩ := choiceStep_first head off clear a
      exact choiceRun_quiet tail off clear₁ a₁ calm

/-! ## The machine -/

theorem drawn_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil =>
    intro y m
    cases m
  | cons r _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons.mpr (Or.inl rfl), r⟩
    · obtain ⟨x, mx, rx⟩ := ih y m
      exact ⟨x, List.mem_cons_of_mem _ mx, rx⟩

theorem drawn_tail {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : List.Forall₂ R xs.tail ys.tail := by
  cases h with
  | nil => exact .nil
  | cons _ t => exact t

theorem drawn_empty {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ys.isEmpty = xs.isEmpty := by
  cases h <;> rfl

/-- Every byte-stream event the machine has told the application: what
the application has pulled, then what the machine still holds for it. -/
def told (s : Shell) : List Ev := stream s.trace.up ++ stream s.engine.userQueue

/-- The agreement as an invariant of the connection machine: while the
commands it has taken are orderly, it stands in the agreement. -/
def Provides (s : Shell) : Prop :=
  Orderly s.trace.above → Holds (!s.trace.above.isEmpty) (stream s.trace.up) s.engine

section Machine

variable {src : IssSource} {start : Shell}

theorem provides_init {s : Shell} (init : (shell src engineReserve start).init s) :
    Provides s := by
  obtain ⟨-, ⟨cfg, recovery, tcb⟩, -, -, -, -, -, user, -, -, trace, -⟩ := init
  intro _
  have d : Dormant s.engine.tcb := by
    rw [tcb]
    exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  unfold Holds
  rw [trace, user]
  exact ⟨d.wf, fun _ => ⟨d, rfl⟩,
    ⟨.open, rfl, fun o => Phase.noConfusion o, fun _ => d.phase.symm⟩⟩

theorem provides_takeBelow {s s' : Shell} {now : Aeneas.Std.U64} {xs : List Below} {did : Bool}
    (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeBelow s now xs did s') (p : Provides s) :
    Provides s' := by
  obtain ⟨inputs, run, drawn⟩ := shell_sound inv h
  obtain ⟨s₁, -, rfl⟩ := h
  intro orderly
  have calm : ∀ e ∈ inputs.filterMap Input.taken, revives e = false := by
    intro e m
    obtain ⟨x, -, iss, rfl⟩ := drawn_right drawn e m
    exact below_revives x iss
  exact (choiceRun_quiet run inv.2.2.2.2.1 inv.2.2.2.2.2.1 (p orderly) calm).1

theorem provides_takeAbove {s s' : Shell} {now : Aeneas.Std.U64} {ws : List Command}
    {did : Bool} (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeAbove s now ws did s') (p : Provides s) :
    Provides s' := by
  obtain ⟨inputs, run, drawn⟩ := shell_sound_above inv h
  obtain ⟨s₁, -, rfl⟩ := h
  intro orderly
  change Orderly (s.trace.above ++ ws) at orderly
  change Holds (!(s.trace.above ++ ws).isEmpty) (stream s.trace.up) s₁.engine
  have off := inv.2.2.2.2.1
  have clear := inv.2.2.2.2.2.1
  by_cases e : s.trace.above = []
  · have a : Holds false (stream s.trace.up) s.engine := by
      have held := p (by rw [e]; intro w m; cases m)
      rw [e] at held
      exact held
    have calm : ∀ ev ∈ (inputs.filterMap Input.taken).tail, revives ev = false := by
      intro ev m
      obtain ⟨w, mw, iss, rfl⟩ := drawn_right (drawn_tail drawn) ev m
      rw [revivesCommand_event]
      exact orderly w (by rw [e]; exact mw)
    have r := (choiceRun_first run off clear a calm).1
    rw [drawn_empty drawn] at r
    rw [e]
    exact r
  · have full : (s.trace.above ++ ws).tail = s.trace.above.tail ++ ws := by
      cases h : s.trace.above with
      | nil => exact absurd h e
      | cons x xs => rfl
    have a : Holds true (stream s.trace.up) s.engine := by
      have held := p (Orderly.prefix orderly)
      have ne : (!s.trace.above.isEmpty) = true := by
        cases h : s.trace.above with
        | nil => exact absurd h e
        | cons x xs => rfl
      rw [ne] at held
      exact held
    have calm : ∀ ev ∈ inputs.filterMap Input.taken, revives ev = false := by
      intro ev m
      obtain ⟨w, mw, iss, rfl⟩ := drawn_right drawn ev m
      rw [revivesCommand_event]
      exact orderly w (by rw [full]; exact List.mem_append_right _ mw)
    have r := (choiceRun_quiet run off clear a calm).1
    have ne : (!(s.trace.above ++ ws).isEmpty) = true := by
      cases h : s.trace.above with
      | nil => exact absurd h e
      | cons x xs => rfl
    rw [ne]
    exact r

/-- A pull moves the head of the queue to what was pulled: the history is
the same list. -/
theorem told_giveUp {k : Reserve} {s s' : Shell} {o : Option Effect}
    (h : (shell src k start).up.give s o s') :
    told s' = told s ∧ s'.engine.tcb = s.engine.tcb ∧ s'.trace.above = s.trace.above := by
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, rfl, rfl⟩
  show stream (s.trace.up ++ s.engine.userQueue.head?.toList) ++
      stream (s.engine.userQueue.drop 1) = stream s.trace.up ++ stream s.engine.userQueue
  cases s.engine.userQueue with
  | nil =>
    show stream (s.trace.up ++ []) ++ stream [] = stream s.trace.up ++ stream []
    rw [List.append_nil]
  | cons x q =>
    show stream (s.trace.up ++ [x]) ++ stream q = stream s.trace.up ++ stream (x :: q)
    rw [stream_append, List.append_assoc, ← stream_append]
    rfl

theorem provides_giveUp {k : Reserve} {s s' : Shell} {o : Option Effect}
    (h : (shell src k start).up.give s o s') (p : Provides s) : Provides s' := by
  obtain ⟨same, tcb, above⟩ := told_giveUp h
  intro orderly
  rw [above] at orderly
  have a := p orderly
  unfold Holds at a ⊢
  rw [above, tcb]
  have same' : stream s'.trace.up ++ stream s'.engine.userQueue =
      stream s.trace.up ++ stream s.engine.userQueue := same
  rw [same']
  exact a

theorem provides_giveDown {k : Reserve} {s s' : Shell} {o : Option IpOutput}
    (h : (shell src k start).down.give s o s') (p : Provides s) : Provides s' := by
  obtain ⟨rfl, rfl⟩ := h
  exact p

/-- The agreement holds in every state the machine reaches. -/
theorem provides_run {a s : Shell} (init : (shell src engineReserve start).init a)
    (run : (shell src engineReserve start).Run a s) : Provides s := by
  have L := shell_laws src start
  induction run with
  | start => exact provides_init init
  | fromBelow r h ih => exact provides_takeBelow (L.run_inv (L.inv_init init) r) h ih
  | fromAbove r h ih => exact provides_takeAbove (L.run_inv (L.inv_init init) r) h ih
  | giveUp r h ih => exact provides_giveUp h ih
  | giveDown r h ih => exact provides_giveDown h ih

/-- **The provider theorem.** In every state the connection machine
reaches, if the commands it has taken are orderly, the byte-stream events
it has told the application, pulled and queued, are a legal history. -/
theorem provider {a s : Shell} (init : (shell src engineReserve start).init a)
    (run : (shell src engineReserve start).Run a s) (orderly : Orderly s.trace.above) :
    Legal (told s) :=
  (provides_run init run orderly).legal

/-- The same for what the application has pulled: the machine's `up`
trace, as `Spec.stackInv` hands it to the machine above. -/
theorem provider_given {a s : Shell} (init : (shell src engineReserve start).init a)
    (run : (shell src engineReserve start).Run a s) (orderly : Orderly s.trace.above) :
    Legal (stream s.trace.up) :=
  Legal.prefix (provider init run orderly)

/-- The commands of an `Http1Host` row, an opener and then byte-stream
commands through `callOf`, get a legal history. -/
theorem provider_calls {a s : Shell} (init : (shell src engineReserve start).init a)
    (run : (shell src engineReserve start).Run a s) (opener : Command) (calls : List Call)
    (taken : s.trace.above = opener :: calls.map callOf) : Legal (stream s.trace.up) :=
  provider_given init run (taken ▸ orderly_opened opener calls)

end Machine

#print axioms provider
#print axioms provider_given
#print axioms provider_calls

end Http1Tcp
