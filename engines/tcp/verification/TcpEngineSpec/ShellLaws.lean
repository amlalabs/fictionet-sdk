import TcpEngineSpec.Shell

/-!
The TCP machine against core's machine laws (Fable's completion plan, "The
machine"): `shell_progress` (`Machines.Spec.Progress`), the test of the
whole shell design. It holds for every reserve whose step polls at least
once, with no hypothesis on the state beyond `Inv` where core's law gives
it.

`shell_laws`, `shell_sound`, `shell_clock` and `shell_bounded` are open;
see HANDOFF.md.
-/

namespace TcpSpec

open Machines Aeneas.Std

/-! ## The clock part of a step -/

/-- Timers never read the clock: moving it changes no deadline. -/
theorem deadlines_advance (t : Tcb) (time : Tick) : deadlines (advance t time) = deadlines t :=
  rfl

theorem nextDeadline_advance (t : Tcb) (time : Tick) :
    nextDeadline (advance t time) = nextDeadline t :=
  rfl

/-- The next deadline is one of the deadlines. -/
theorem nextDeadline_mem {t : Tcb} {d : Tick} (h : nextDeadline t = some d) : d ∈ deadlines t := by
  obtain ⟨m, eq, facts⟩ := nextDeadline_fold (deadlines t) none
  unfold nextDeadline at h
  rw [eq] at h
  by_cases empty : deadlines t = []
  · simp [empty] at h
  · simp only [empty, ↓reduceIte, Option.some.injEq] at h
    subst h
    rcases (facts empty).2.2 with member | none
    · exact member
    · cases none

/-- Moving the clock leaves the room for the engine's own work as it was. -/
theorem workRoom_advance (k : Reserve) (e : Engine) (time : Tick) :
    ({ e with tcb := advance e.tcb time } : Engine).WorkRoom k ↔ e.WorkRoom k :=
  Iff.rfl

/-- A clock part that polled nothing: it ran out of polls, stalled on a
due timer without room, or moved the clock past no deadline. -/
theorem Clock.idle_cases {k : Reserve} {c : Choice} {n : Nat} {s e : Engine} {target : Tick}
    (h : Clock k c n s target false e) :
    (n = 0 ∧ e = s) ∨
      (∃ d, nextDeadline s.tcb = some d ∧ d ≤ target ∧ ¬ s.WorkRoom k ∧ e = s) ∨
      ((∀ d ∈ deadlines s.tcb, target < d) ∧ e = { s with tcb := advance s.tcb target }) := by
  cases h with
  | rest clear => exact Or.inr (Or.inr ⟨clear, rfl⟩)
  | stall earliest due full => exact Or.inr (Or.inl ⟨_, earliest, due, full, rfl⟩)
  | out => exact Or.inl ⟨rfl, rfl⟩

/-- A clock part that polled began with a due timer and room for it. -/
theorem Clock.polled {k : Reserve} {c : Choice} {n : Nat} {s e : Engine} {target : Tick}
    (h : Clock k c n s target true e) :
    ∃ d, nextDeadline s.tcb = some d ∧ d ≤ target ∧ s.WorkRoom k := by
  cases h with
  | service earliest due room => exact ⟨_, earliest, due, room⟩

/-- A clock part that polled nothing left the room for own work as it was. -/
theorem Clock.idle_workRoom {k : Reserve} {c : Choice} {n : Nat} {s e : Engine} {target : Tick}
    (h : Clock k c n s target false e) : e.WorkRoom k ↔ s.WorkRoom k := by
  rcases h.idle_cases with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact workRoom_advance k s target

/-- With at least one poll, a clock part that polled nothing had no due
timer with room for it. -/
theorem Clock.idle_none_due {k : Reserve} {c : Choice} {n : Nat} {s e : Engine} {target : Tick}
    (polls : 0 < n) (h : Clock k c n s target false e) :
    ¬ ∃ d, nextDeadline s.tcb = some d ∧ d ≤ target ∧ s.WorkRoom k := by
  rintro ⟨d, earliest, due, room⟩
  rcases h.idle_cases with ⟨zero, _⟩ | ⟨d', earliest', _, full, _⟩ | ⟨clear, _⟩
  · omega
  · exact full room
  · exact absurd due (Nat.not_le.mpr (clear d (nextDeadline_mem earliest)))

/-! ## A step -/

/-- A step that answers that it did nothing took nothing, polled nothing,
and settled nothing: only the clock may have moved, past no deadline. -/
theorem StepWith.quiet {X : Type} {k : Reserve} {room : Shell → Prop}
    {T : Engine → X → Engine → Prop} {s : Shell} {now : U64} {xs : List X} {s₁ : Shell}
    (h : StepWith k room T s now xs false s₁) :
    xs = [] ∧ s₁.owed = s.owed ∧
      Clock k s.choice k.polls s.engine (target s.engine.tcb.now now.val) false s₁.engine ∧
      ¬ (s.owed = true ∧ s₁.engine.WorkRoom k) := by
  obtain ⟨ticked, e₁, e₂, clock, takes, yes, no⟩ := h
  have notRan : ¬ (ticked = true ∨ xs ≠ [] ∨ (s.owed = true ∧ e₂.WorkRoom k)) := by
    intro ran
    simpa using (yes ran).1
  simp only [not_or, ne_eq, Decidable.not_not, Bool.not_eq_true] at notRan
  obtain ⟨untick, empty, unowed⟩ := notRan
  obtain ⟨-, rfl⟩ := no (by simp [untick, empty, unowed])
  subst untick empty
  simp only at takes
  subst takes
  exact ⟨rfl, rfl, clock, unowed⟩

/-- A step that took nothing and answers that it did something polled a
due timer with room, or ran a settle that was owed and had room. -/
theorem StepWith.idle {X : Type} {k : Reserve} {room : Shell → Prop}
    {T : Engine → X → Engine → Prop} {s : Shell} {now : U64} {s₁ : Shell}
    (h : StepWith k room T s now ([] : List X) true s₁) :
    (∃ d, nextDeadline s.engine.tcb = some d ∧ d ≤ target s.engine.tcb.now now.val ∧
        s.engine.WorkRoom k) ∨
      (s.owed = true ∧ s.engine.WorkRoom k) := by
  obtain ⟨ticked, e₁, e₂, clock, takes, yes, no⟩ := h
  simp only at takes
  subst takes
  cases ticked with
  | true => exact Or.inl clock.polled
  | false =>
    by_cases owed : s.owed = true ∧ e₂.WorkRoom k
    · exact Or.inr ⟨owed.1, clock.idle_workRoom.mp owed.2⟩
    · have := (no (by simpa using owed)).1
      cases this

/-! ## The wake -/

theorem u64_ofNat_val {d : Nat} (small : d < 2 ^ 64) : (⟨BitVec.ofNat 64 d⟩ : U64).val = d := by
  show (BitVec.ofNat 64 d).toNat = d
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt small

theorem horizon_lt : horizon < 2 ^ 64 := by
  unfold horizon
  decide

/-- The wake has come at `now` exactly when a step at `now` has work of
its own: room for it, and a settle owed or a timer due by the step's
target. -/
theorem wake_due (k : Reserve) (s : Shell) (now : U64) (inside : s.engine.tcb.now < horizon) :
    Due (wake k s) now ↔ s.engine.WorkRoom k ∧
      (s.owed = true ∨ ∃ d, nextDeadline s.engine.tcb = some d ∧
        d ≤ target s.engine.tcb.now now.val) := by
  have below := le_target now.val inside
  unfold wake
  by_cases room : s.engine.WorkRoom k
  · simp only [room, not_true_eq_false, ↓reduceIte, true_and]
    by_cases owed : s.owed = true
    · simp only [owed, ↓reduceIte, true_or, iff_true]
      exact due_zero now
    · simp only [owed, Bool.false_eq_true, ↓reduceIte, false_or]
      cases next : nextDeadline s.engine.tcb with
      | none => simp [Due]
      | some d =>
        simp only [Option.some.injEq, exists_eq_left']
        by_cases early : d ≤ s.engine.tcb.now
        · simp only [early, ↓reduceIte]
          exact iff_of_true (due_zero now) (early.trans below)
        · simp only [early, ↓reduceIte]
          have caps : target s.engine.tcb.now now.val ≤ horizon - 1 := Nat.min_le_right _ _
          have reach : target s.engine.tcb.now now.val ≤ max s.engine.tcb.now now.val :=
            Nat.min_le_left _ _
          by_cases inDomain : d < horizon
          · simp only [inDomain, ↓reduceIte]
            show (⟨BitVec.ofNat 64 d⟩ : U64) ≤ now ↔ _
            rw [UScalar.le_equiv, u64_ofNat_val (inDomain.trans horizon_lt)]
            constructor
            · intro le
              exact Nat.le_min.mpr ⟨le_max_of_le_right le, Nat.le_sub_one_of_lt inDomain⟩
            · intro le
              rcases le_max_iff.mp (le.trans reach) with clock | caller
              · exact absurd clock early
              · exact caller
          · simp only [inDomain, ↓reduceIte]
            simp only [Due, false_iff]
            intro le
            have positive : horizon ≠ 0 := by unfold horizon; decide
            exact inDomain (Nat.lt_of_le_of_lt (le.trans caps) (Nat.sub_one_lt positive))
  · simp only [room, not_false_eq_true, ↓reduceIte, false_and, iff_false]
    exact id

/-- Moving the clock past no deadline leaves the wake as it was. -/
theorem wake_advance (k : Reserve) (s : Shell) (time : Tick)
    (clear : ∀ d ∈ deadlines s.engine.tcb, time < d) :
    wake k { s with engine := { s.engine with tcb := advance s.engine.tcb time } } = wake k s := by
  unfold wake
  by_cases room : s.engine.WorkRoom k
  · have room' : ({ s.engine with tcb := advance s.engine.tcb time } : Engine).WorkRoom k := room
    simp only [room, room', not_true_eq_false, ↓reduceIte, nextDeadline_advance]
    by_cases owed : s.owed = true
    · simp only [owed, ↓reduceIte]
    · simp only [owed, Bool.false_eq_true, ↓reduceIte]
      cases next : nextDeadline s.engine.tcb with
      | none => rfl
      | some d =>
        have late : time < d := clear d (nextDeadline_mem next)
        have same : d ≤ (advance s.engine.tcb time).now ↔ d ≤ s.engine.tcb.now := by
          show d ≤ max s.engine.tcb.now time ↔ _
          constructor
          · intro le
            rcases le_max_iff.mp le with clock | caller
            · exact clock
            · exact absurd caller (Nat.not_le.mpr late)
          · exact fun le => le_max_of_le_left le
        simp only [same]
  · have room' : ¬ ({ s.engine with tcb := advance s.engine.tcb time } : Engine).WorkRoom k := room
    simp only [room, room', not_false_eq_true, ↓reduceIte]

/-- A step that polled nothing and settled nothing leaves a state a
neighbor cannot tell from the one before. -/
theorem shell_same {src : IssSource} {k : Reserve} {start s s' : Shell} {n : Nat} {time : Tick}
    (owed : s'.owed = s.owed) (clock : Clock k s.choice n s.engine time false s'.engine) :
    (shell src k start).Same s s' := by
  obtain ⟨e', c', o', tr'⟩ := s'
  simp only at owed clock
  subst owed
  rcases clock.idle_cases with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨clear, rfl⟩
  · exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl, Iff.rfl⟩
  · exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl, Iff.rfl⟩
  · refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, ?_, Iff.rfl⟩
    exact ((wake_advance k { s with choice := c', trace := tr' } time clear).trans rfl).symm

/-! ## Progress -/

/-- `Machines.Spec.Progress` for the TCP machine: a step that says it did
nothing changed nothing a neighbor sees; a wake that has come is work the
step does; a step that took nothing and did something had its wake come;
no room has a cause a neighbor sees; and a machine starts unspent. -/
theorem shell_progress (src : IssSource) (k : Reserve) (start : Shell) (polls : 0 < k.polls) :
    (shell src k start).Progress where
  quietBelow := by
    rintro s now xs s' ⟨s₁, step, rfl⟩
    obtain ⟨empty, owed, clock, -⟩ := step.quiet
    subst empty
    exact ⟨rfl, shell_same (s' := { s₁ with trace := _ }) owed clock⟩
  quietAbove := by
    rintro s now ws s' ⟨s₁, step, rfl⟩
    obtain ⟨empty, owed, clock, -⟩ := step.quiet
    subst empty
    exact ⟨rfl, shell_same (s' := { s₁ with trace := _ }) owed clock⟩
  worksBelow := by
    rintro s now xs did s' inv due ⟨s₁, step, -⟩
    cases did with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨-, -, clock, unowed⟩ := step.quiet
      obtain ⟨room, work⟩ := (wake_due k s now inv.2.2.2.2.2.2.2.2.1).mp due
      rcases work with owed | timer
      · exact unowed ⟨owed, clock.idle_workRoom.mpr room⟩
      · obtain ⟨d, next, le⟩ := timer
        exact clock.idle_none_due polls ⟨d, next, le, room⟩
  worksAbove := by
    rintro s now ws did s' inv due ⟨s₁, step, -⟩
    cases did with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨-, -, clock, unowed⟩ := step.quiet
      obtain ⟨room, work⟩ := (wake_due k s now inv.2.2.2.2.2.2.2.2.1).mp due
      rcases work with owed | timer
      · exact unowed ⟨owed, clock.idle_workRoom.mpr room⟩
      · obtain ⟨d, next, le⟩ := timer
        exact clock.idle_none_due polls ⟨d, next, le, room⟩
  idleBelow := by
    rintro s now s' inv ⟨s₁, step, -⟩
    apply (wake_due k s now inv.2.2.2.2.2.2.2.2.1).mpr
    rcases step.idle with ⟨d, next, le, room⟩ | ⟨owed, room⟩
    · exact ⟨room, Or.inr ⟨d, next, le⟩⟩
    · exact ⟨room, Or.inl owed⟩
  idleAbove := by
    rintro s now s' inv ⟨s₁, step, -⟩
    apply (wake_due k s now inv.2.2.2.2.2.2.2.2.1).mpr
    rcases step.idle with ⟨d, next, le, room⟩ | ⟨owed, room⟩
    · exact ⟨room, Or.inr ⟨d, next, le⟩⟩
    · exact ⟨room, Or.inl owed⟩
  blocked := by
    rintro s ⟨-, -, sized, -, -, -, batch, deferred, -⟩ full
    by_cases spent : s.engine.Spent
    · exact Or.inr (Or.inr (Or.inr spent))
    · have noRoom : ¬ s.engine.Room k := by
        intro room
        rcases full with below | above
        · exact below ⟨spent, room⟩
        · exact above ⟨spent, batch, room⟩
      rcases room_blocked s.engine sized ⟨batch, deferred⟩ noRoom with ip | user
      · exact Or.inr (Or.inl ip)
      · exact Or.inl user
  live := by
    rintro s ⟨-, ⟨cfg, recovery, tcb⟩, -⟩
    show ¬ s.engine.Spent
    unfold Engine.Spent
    rw [tcb]
    simp only [initial, horizon]
    decide

#print axioms shell_progress

end TcpSpec
