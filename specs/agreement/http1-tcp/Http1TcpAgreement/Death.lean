import Http1TcpAgreement.Provider

/-!
# No connection ends silently

`eventOf` gives `.error` no byte-stream event (`Convert.lean`). That is
sound only if a byte-stream user still learns of every end. It does:

`death_is_told`: from a state of the connection machine that keeps its
invariant and is not CLOSED, to any later state that is CLOSED, the
byte-stream events told in between hold the last event (`.failed` or
`.closed`). No hypothesis on the commands.

`last_word`: with orderly commands the last event is also the final entry
of the history (`provider`).
-/

namespace Http1Tcp

open TcpSpec Machines

set_option pp.structureInstances false

/-- A legal history that holds a last event ends with it. -/
theorem Legal.ends {es : List Ev} (h : Legal es) (told : Last es) :
    ∃ before e, es = before ++ [e] ∧ last e = true := by
  obtain ⟨octets, ending, closing, rfl, ho, hn, hc⟩ := h.shape
  rcases hc with rfl | ⟨e, rfl, l⟩
  · obtain ⟨e, m, l⟩ := told
    rw [List.append_nil] at m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨span, rfl⟩ := ho e m
      cases l
    · rcases hn with rfl | ⟨why, rfl⟩
      · cases m
      · rw [List.mem_singleton.mp m] at l
        cases l
  · exact ⟨octets ++ ending, e, rfl, l⟩

/-! ## Runs of the public relation -/

theorem choiceStep_told {src : IssSource} {c : Choice} {s s' : Engine} {i : Input}
    (h : ChoiceStep src c s i s') (off : c.reopenTimeWait = false)
    (clear : s.previousTimeWait = none) :
    ∃ more, stream s'.userQueue = stream s.userQueue ++ more ∧
      (s'.tcb.state = .closed → s.tcb.state = .closed ∨ Last more) ∧
      s'.previousTimeWait = none := by
  cases h with
  | event allowed iss batch fits =>
    rename_i e
    refine ⟨stream (step s.tcb c s.tcb.now e).2, enqueue_stream _ _, fun dead => ?_,
      enqueue_noReopen s c _ e clear off⟩
    rw [enqueue_tcb_clear _ _ clear] at dead
    exact (step_flow s.tcb c _ e off).closes dead
  | rest batch free =>
    exact ⟨[], (List.append_nil _).symm, fun dead => Or.inl dead, clear⟩
  | poll batch earliest due allowed fits =>
    refine ⟨_, enqueue_stream _ _, fun dead => ?_, enqueue_noReopen s c _ .poll clear off⟩
    rw [enqueue_tcb_clear _ _ clear] at dead
    exact (step_flow s.tcb c _ .poll off).closes dead

theorem choiceRun_told {src : IssSource} {c : Choice} {s s' : Engine} {inputs : List Input}
    (run : ChoiceRun src c s inputs s') (off : c.reopenTimeWait = false)
    (clear : s.previousTimeWait = none) :
    ∃ more, stream s'.userQueue = stream s.userQueue ++ more ∧
      (s'.tcb.state = .closed → s.tcb.state = .closed ∨ Last more) := by
  induction run with
  | nil s => exact ⟨[], (List.append_nil _).symm, fun dead => Or.inl dead⟩
  | cons head tail ih =>
    obtain ⟨m₁, e₁, c₁, clear₁⟩ := choiceStep_told head off clear
    obtain ⟨m₂, e₂, c₂⟩ := ih clear₁
    refine ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc], fun dead => ?_⟩
    rcases c₂ dead with d | ⟨e, m, l⟩
    · rcases c₁ d with d | ⟨e, m, l⟩
      · exact Or.inl d
      · exact Or.inr ⟨e, List.mem_append_left _ m, l⟩
    · exact Or.inr ⟨e, List.mem_append_right _ m, l⟩

/-! ## The machine -/

/-- From `s` to `s'` the history only grew, and if `s'` is CLOSED then `s`
was or the growth holds the last event. -/
def Extends (s s' : Shell) : Prop :=
  ∃ more, told s' = told s ++ more ∧
    (s'.engine.tcb.state = .closed → s.engine.tcb.state = .closed ∨ Last more)

theorem Extends.refl (s : Shell) : Extends s s :=
  ⟨[], (List.append_nil _).symm, fun dead => Or.inl dead⟩

theorem Extends.trans {a b c : Shell} (x : Extends a b) (y : Extends b c) : Extends a c := by
  obtain ⟨m₁, e₁, c₁⟩ := x
  obtain ⟨m₂, e₂, c₂⟩ := y
  refine ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc], fun dead => ?_⟩
  rcases c₂ dead with d | ⟨e, m, l⟩
  · rcases c₁ d with d | ⟨e, m, l⟩
    · exact Or.inl d
    · exact Or.inr ⟨e, List.mem_append_left _ m, l⟩
  · exact Or.inr ⟨e, List.mem_append_right _ m, l⟩

section Machine

variable {src : IssSource} {start : Shell}

theorem extends_takeBelow {s s' : Shell} {now : Aeneas.Std.U64} {xs : List Below} {did : Bool}
    (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeBelow s now xs did s') : Extends s s' := by
  obtain ⟨inputs, run, -⟩ := shell_sound inv h
  obtain ⟨s₁, -, rfl⟩ := h
  obtain ⟨more, eq, cl⟩ := choiceRun_told run inv.2.2.2.2.1 inv.2.2.2.2.2.1
  refine ⟨more, ?_, cl⟩
  show stream s.trace.up ++ stream s₁.engine.userQueue =
    stream s.trace.up ++ stream s.engine.userQueue ++ more
  rw [List.append_assoc]
  exact congrArg (fun q => stream s.trace.up ++ q) eq

theorem extends_takeAbove {s s' : Shell} {now : Aeneas.Std.U64} {ws : List Command} {did : Bool}
    (inv : (shell src engineReserve start).Inv s)
    (h : (shell src engineReserve start).takeAbove s now ws did s') : Extends s s' := by
  obtain ⟨inputs, run, -⟩ := shell_sound_above inv h
  obtain ⟨s₁, -, rfl⟩ := h
  obtain ⟨more, eq, cl⟩ := choiceRun_told run inv.2.2.2.2.1 inv.2.2.2.2.2.1
  refine ⟨more, ?_, cl⟩
  show stream s.trace.up ++ stream s₁.engine.userQueue =
    stream s.trace.up ++ stream s.engine.userQueue ++ more
  rw [List.append_assoc]
  exact congrArg (fun q => stream s.trace.up ++ q) eq

theorem extends_giveUp {k : Reserve} {s s' : Shell} {o : Option Effect}
    (h : (shell src k start).up.give s o s') : Extends s s' := by
  obtain ⟨same, tcb, -⟩ := told_giveUp h
  exact ⟨[], by rw [List.append_nil]; exact same, fun dead => Or.inl (by rw [← tcb]; exact dead)⟩

theorem extends_giveDown {k : Reserve} {s s' : Shell} {o : Option IpOutput}
    (h : (shell src k start).down.give s o s') : Extends s s' := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[], (List.append_nil _).symm, fun dead => Or.inl dead⟩

theorem extends_run {s₁ s₂ : Shell} (inv : (shell src engineReserve start).Inv s₁)
    (later : (shell src engineReserve start).Run s₁ s₂) : Extends s₁ s₂ := by
  have L := shell_laws src start
  induction later with
  | start => exact Extends.refl _
  | fromBelow r h ih => exact ih.trans (extends_takeBelow (L.run_inv inv r) h)
  | fromAbove r h ih => exact ih.trans (extends_takeAbove (L.run_inv inv r) h)
  | giveUp r h ih => exact ih.trans (extends_giveUp h)
  | giveDown r h ih => exact ih.trans (extends_giveDown h)

/-- **No silent end.** From a state that is not CLOSED to a later state
that is, the machine told the application the last event in between. -/
theorem death_is_told {s₁ s₂ : Shell} (inv : (shell src engineReserve start).Inv s₁)
    (later : (shell src engineReserve start).Run s₁ s₂)
    (alive : s₁.engine.tcb.state ≠ .closed) (dead : s₂.engine.tcb.state = .closed) :
    ∃ more, told s₂ = told s₁ ++ more ∧ Last more := by
  obtain ⟨more, eq, cl⟩ := extends_run inv later
  exact ⟨more, eq, (cl dead).resolve_left alive⟩

/-- With orderly commands, the end of a connection is the final entry of
its history: the history is `before ++ [e]` with `e` the last event. -/
theorem last_word {a s₁ s₂ : Shell} (init : (shell src engineReserve start).init a)
    (run : (shell src engineReserve start).Run a s₁)
    (later : (shell src engineReserve start).Run s₁ s₂)
    (orderly : Orderly s₂.trace.above)
    (alive : s₁.engine.tcb.state ≠ .closed) (dead : s₂.engine.tcb.state = .closed) :
    ∃ before e, told s₂ = before ++ [e] ∧ last e = true := by
  have L := shell_laws src start
  obtain ⟨more, eq, e, m, l⟩ := death_is_told (L.run_inv (L.inv_init init) run) later alive dead
  exact (provider init (run.trans later) orderly).ends
    ⟨e, by rw [eq]; exact List.mem_append_right _ m, l⟩

end Machine

#print axioms death_is_told
#print axioms last_word

end Http1Tcp
