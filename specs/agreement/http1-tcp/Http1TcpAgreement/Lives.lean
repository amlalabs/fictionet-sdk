import Http1TcpAgreement.Death

/-!
# Whatever the commands: a sequence of legal lives

`provider` needs orderly commands. Without that hypothesis the connection
machine can be opened again after its connection ended (`activeOpen` on a
CLOSED TCB), and its history is then more than one life. This file proves
what holds for every command sequence:

`lives`: in every state the machine reaches, the byte-stream events it has
told are a sequence of legal lives (`Lives`): each life is octets, at most
one end, and its last event; a new life starts only after the last event
of the one before; the final life may still be open.

So the machine's promise upward needs no assumption about its neighbor: a
TCP host can put `Lives` of each row's notices in its `GuaranteesUp`
(`Machines.Spec.Laws.guarantees` takes no hypothesis), and the pair with
`Http1Host` gets the single life from `Http1Host`'s orderly commands
(`provider`).
-/

namespace Http1Tcp

open TcpSpec Machines

set_option pp.structureInstances false

/-- After the last event a history starts again. -/
def Phase.again : Phase → Phase
  | .over => .open
  | p => p

/-- A history of lives from a phase: as `Phase.run`, and after a last
event the next event starts a new life. -/
def Lives.run : Phase → List Ev → Option Phase
  | p, [] => some p
  | p, e :: es => (p.again.next e).bind (fun q => Lives.run q es)

/-- A sequence of legal lives: each but the final one ends with its last
event, and none holds an octet after its end. -/
def Lives (es : List Ev) : Prop := (Lives.run .open es).isSome = true

theorem Lives.run_append (p : Phase) (xs ys : List Ev) :
    Lives.run p (xs ++ ys) = (Lives.run p xs).bind (fun q => Lives.run q ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, Lives.run]
    cases p.again.next x with
    | none => rfl
    | some q => exact ih q

/-- A legal continuation of one life is a continuation of lives. -/
theorem Lives.of_run {p r : Phase} {es : List Ev} (h : Phase.run p es = some r)
    (live : p ≠ .over) : Lives.run p es = some r := by
  induction es generalizing p with
  | nil => exact h
  | cons e es ih =>
    have same : p.again = p := by
      cases p <;> first | rfl | exact absurd rfl live
    simp only [Phase.run] at h
    simp only [Lives.run, same]
    cases hq : p.next e with
    | none => simp [hq] at h
    | some q =>
      simp only [hq, Option.bind_some] at h ⊢
      by_cases o : q = .over
      · subst o
        obtain ⟨rfl, rfl⟩ := Phase.over_run h
        rfl
      · exact ih h o

/-- The first event of a nonempty continuation does not care whether the
life before has ended. -/
theorem Lives.again_run (q : Phase) {es : List Ev} (some : es ≠ []) :
    Lives.run q es = Lives.run q.again es := by
  cases es with
  | nil => exact absurd rfl some
  | cons e es =>
    have twice : q.again.again = q.again := by cases q <;> rfl
    simp only [Lives.run, twice]

/-- One legal life is a sequence of lives. -/
theorem Legal.lives {es : List Ev} (h : Legal es) : Lives es := by
  unfold Legal at h
  unfold Lives
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
  rw [Lives.of_run hq (fun o => Phase.noConfusion o)]
  rfl

theorem Lives.prefix {xs ys : List Ev} (h : Lives (xs ++ ys)) : Lives xs := by
  unfold Lives at h ⊢
  rw [Lives.run_append] at h
  cases hx : Lives.run .open xs with
  | none => simp [hx] at h
  | some q => rfl

/-! ## The invariant -/

/-- The TCB stands where its history of lives says: in the phase of the
life that is open, or between two lives. -/
def Living (w : List Ev) (t : Tcb) : Prop :=
  Wf t ∧ ∃ q, Lives.run .open w = some q ∧ q.again = phaseOf t

theorem Living.lives {w : List Ev} {t : Tcb} (a : Living w t) : Lives w := by
  obtain ⟨-, q, run, -⟩ := a
  unfold Lives
  rw [run]
  rfl

theorem Living.same {w : List Ev} {t u : Tcb} (a : Living w t) (s : Same t u) : Living w u := by
  obtain ⟨wf, q, run, eq⟩ := a
  exact ⟨s.wf wf, q, run, by rw [s.phase]; exact eq⟩

/-- Every step keeps it, whatever the event. -/
theorem Living.next {w : List Ev} {t : Tcb} (a : Living w t) (c : Choice) (time : Tick)
    (e : TcpSpec.Event) (off : c.reopenTimeWait = false) :
    Living (w ++ stream (step t c time e).2) (step t c time e).1 := by
  have flow := step_flow t c time e off
  obtain ⟨wf, q, run, eq⟩ := a
  obtain ⟨r, run₂, over₂, live₂⟩ := flow.moves wf
  refine ⟨flow.wf wf, ?_⟩
  by_cases none : stream (step t c time e).2 = []
  · rw [none] at run₂
    have same : r = phaseOf t := (Option.some.inj run₂).symm
    refine ⟨q, by rw [none, List.append_nil]; exact run, ?_⟩
    rw [eq, ← same]
    exact live₂ (same ▸ phaseOf_live t)
  · refine ⟨r, ?_, ?_⟩
    · rw [Lives.run_append, run, Option.bind_some, Lives.again_run q none, eq]
      exact Lives.of_run run₂ (phaseOf_live t)
    · by_cases o : r = .over
      · rw [o]
        exact (over₂ o).phase.symm
      · rw [← live₂ o]
        cases r <;> first | rfl | exact absurd rfl o

theorem choiceStep_living {src : IssSource} {c : Choice} {s s' : Engine} {i : Input}
    (h : ChoiceStep src c s i s') (off : c.reopenTimeWait = false)
    (clear : s.previousTimeWait = none) {pulled : List Ev}
    (a : Living (pulled ++ stream s.userQueue) s.tcb) :
    Living (pulled ++ stream s'.userQueue) s'.tcb ∧ s'.previousTimeWait = none := by
  cases h with
  | event allowed iss batch fits =>
    rename_i e
    refine ⟨?_, enqueue_noReopen s c _ e clear off⟩
    rw [enqueue_tcb_clear _ _ clear, enqueue_stream, ← List.append_assoc]
    exact a.next c _ e off
  | rest batch free => exact ⟨a.same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, clear⟩
  | poll batch earliest due allowed fits =>
    refine ⟨?_, enqueue_noReopen s c _ .poll clear off⟩
    rw [enqueue_tcb_clear _ _ clear, enqueue_stream, ← List.append_assoc]
    exact a.next c _ .poll off

theorem choiceRun_living {src : IssSource} {c : Choice} {s s' : Engine} {inputs : List Input}
    (run : ChoiceRun src c s inputs s') (off : c.reopenTimeWait = false)
    (clear : s.previousTimeWait = none) {pulled : List Ev}
    (a : Living (pulled ++ stream s.userQueue) s.tcb) :
    Living (pulled ++ stream s'.userQueue) s'.tcb := by
  induction run with
  | nil s => exact a
  | cons head tail ih =>
    obtain ⟨a₁, clear₁⟩ := choiceStep_living head off clear a
    exact ih clear₁ a₁

/-! ## The machine -/

/-- The invariant of the connection machine: its history is a sequence of
lives and its TCB stands where the history says. -/
def Alive (s : Shell) : Prop := Living (told s) s.engine.tcb

section Machine

variable {src : IssSource} {start : Shell}

theorem alive_init {s : Shell} (init : (shell src engineReserve start).init s) : Alive s := by
  obtain ⟨-, ⟨cfg, recovery, tcb⟩, -, -, -, -, -, user, -, -, trace, -⟩ := init
  have d : Dormant s.engine.tcb := by
    rw [tcb]
    exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  unfold Alive told
  rw [trace, user]
  exact ⟨d.wf, .open, rfl, d.phase.symm⟩

theorem alive_takeBelow {s s' : Shell} {now : Aeneas.Std.U64} {xs : List Below} {did : Bool}
    (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeBelow s now xs did s') (a : Alive s) :
    Alive s' := by
  obtain ⟨inputs, run, -⟩ := shell_sound inv h
  obtain ⟨s₁, -, rfl⟩ := h
  exact choiceRun_living run inv.2.2.2.2.1 inv.2.2.2.2.2.1 a

theorem alive_takeAbove {s s' : Shell} {now : Aeneas.Std.U64} {ws : List Command} {did : Bool}
    (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeAbove s now ws did s') (a : Alive s) :
    Alive s' := by
  obtain ⟨inputs, run, -⟩ := shell_sound_above inv h
  obtain ⟨s₁, -, rfl⟩ := h
  exact choiceRun_living run inv.2.2.2.2.1 inv.2.2.2.2.2.1 a

theorem alive_giveUp {k : Reserve} {s s' : Shell} {o : Option Effect}
    (h : (shell src k start).up.give s o s') (a : Alive s) : Alive s' := by
  obtain ⟨same, tcb, -⟩ := told_giveUp h
  unfold Alive at a ⊢
  rw [same, tcb]
  exact a

theorem alive_giveDown {k : Reserve} {s s' : Shell} {o : Option IpOutput}
    (h : (shell src k start).down.give s o s') (a : Alive s) : Alive s' := by
  obtain ⟨rfl, rfl⟩ := h
  exact a

theorem alive_run {a s : Shell} (init : (shell src engineReserve start).init a)
    (run : (shell src engineReserve start).Run a s) : Alive s := by
  have L := shell_laws src start
  induction run with
  | start => exact alive_init init
  | fromBelow r h ih => exact alive_takeBelow (L.run_inv (L.inv_init init) r) h ih
  | fromAbove r h ih => exact alive_takeAbove (L.run_inv (L.inv_init init) r) h ih
  | giveUp r h ih => exact alive_giveUp h ih
  | giveDown r h ih => exact alive_giveDown h ih

/-- **Whatever the commands.** In every state the connection machine
reaches, the byte-stream events it has told are a sequence of legal
lives. -/
theorem lives {a s : Shell} (init : (shell src engineReserve start).init a)
    (run : (shell src engineReserve start).Run a s) : Lives (told s) :=
  (alive_run init run).lives

/-- The same for what the application has pulled: a promise the machine
can make upward with no assumption on its neighbor. -/
theorem lives_given {a s : Shell} (init : (shell src engineReserve start).init a)
    (run : (shell src engineReserve start).Run a s) : Lives (stream s.trace.up) :=
  Lives.prefix (lives init run)

end Machine

#print axioms lives
#print axioms lives_given

end Http1Tcp
