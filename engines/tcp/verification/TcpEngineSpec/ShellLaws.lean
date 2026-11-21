import TcpEngineSpec.ShellStamps

/-!
The TCP machine against core's machine laws (Fable's completion plan, "The
machine"): `shell_progress` (`Machines.Spec.Progress`), the test of the
whole shell design. It holds for every reserve whose step polls at least
once, with no hypothesis on the state beyond `Inv` where core's law gives
it.

`shell_laws` (`Machines.Spec.Laws`) holds for the Rust reserve
(`engineReserve`): `effects_bound` and `work_bound` are proved for its
numbers, so the invariant's `Fits` is kept (ShellInv.lean).
`shell_bounded` is in ShellBounds.lean.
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

/-! ## Laws -/

section Laws

variable {src : IssSource} {start : Shell}

/-- The invariant gives `Mid` for the start's pair and delivery limit, and
a clear batch. -/
theorem inv_mid {s : Shell} (inv : (shell src engineReserve start).Inv s) :
    Mid start.engine.pair start.engine.tcb.deliveryLimit s.choice s.engine ∧
      s.engine.tcb.Clear := by
  obtain ⟨wf, fits, sized, allowed, syn, saved, batch, deferred, -, pair, limit, down, up, -, carried,
    limits, within, sendSize, receiveSize, words⟩ :=
    inv
  exact ⟨⟨wf, fits, sized, allowed, fun old h => ⟨syn old h, saved old h⟩, pair, limit,
    fun o m => down o (List.mem_append_left _ m), fun u m => up u (List.mem_append_left _ m),
    fun _ => deferred, carried, limits, within, sendSize, receiveSize, words⟩, ⟨batch, deferred⟩⟩

/-- The invariant gives E10 (`EStamp`). -/
theorem inv_stamp {k : Reserve} {s : Shell} (inv : (shell src k start).Inv s) : EStamp s.engine :=
  inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The invariant gives the cores' invariants (`Tcb.Carried`). -/
theorem inv_carried {k : Reserve} {s : Shell} (inv : (shell src k start).Inv s) :
    s.engine.tcb.Carried :=
  inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `Mid` after a step, with a clear batch, the same choice, the clock
inside the domain and the traces toward the neighbors unchanged, gives the
invariant back. -/
theorem inv_of_mid {s s' : Shell} (inv : (shell src engineReserve start).Inv s)
    (mid : Mid start.engine.pair start.engine.tcb.deliveryLimit s.choice s'.engine)
    (clear : s'.engine.tcb.Clear) (choice : s'.choice = s.choice)
    (now : s'.engine.tcb.now < horizon) (down : s'.trace.down = s.trace.down)
    (up : s'.trace.up = s.trace.up) (stamp : EStamp s'.engine) :
    (shell src engineReserve start).Inv s' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, downs, ups, -⟩ := inv
  refine ⟨mid.wf, mid.fits, mid.sized, by rw [choice]; exact mid.allowed,
    fun old h => (mid.saved old h).1, fun old h => by rw [choice]; exact (mid.saved old h).2,
    clear.1, clear.2, now, mid.pair, mid.limit, ?_, ?_, stamp, mid.carried,
    mid.limits, mid.within, mid.sendSize, mid.receiveSize, mid.words⟩
  · intro o m
    rcases List.mem_append.mp m with m | m
    · exact mid.down o m
    · rw [down] at m
      exact downs o (List.mem_append_right _ m)
  · intro u m
    rcases List.mem_append.mp m with m | m
    · exact mid.up u m
    · rw [up] at m
      exact ups u (List.mem_append_right _ m)

/-- A step keeps `Mid` and E10 and ends with a clear batch, given that its
inputs keep them when the first is taken with room for one input. The
first input reads its room before the clock, so it starts within one cycle
and one event of the margin (`Clock.within`, `Clock.words`). -/
theorem StepWith.mid {X : Type} {room : Shell → Prop} {T : Engine → X → Engine → Prop}
    {P : SocketPair} {L : UInt64} {s s₁ : Shell} {now : U64} {xs : List X} {did : Bool}
    (h : StepWith engineReserve room T s now xs did s₁)
    (mid : Mid P L s.choice s.engine) (clear : s.engine.tcb.Clear) (st : EStamp s.engine)
    (roomOf : room s → ¬ s.engine.Spent ∧ s.engine.Room engineReserve)
    (takes : ∀ {e₁ e₂ : Engine} {x : X} {rest : List X}, Mid P L s.choice e₁ → e₁.tcb.Clear →
      e₁.tcb.Within 2 → e₁.tcb.WordsWithin 2 → e₁.Free engineReserve.ip engineReserve.user →
      EStamp e₁ → (∃ m, T e₁ x m ∧ Takes engineReserve T m rest e₂) →
      Mid P L s.choice e₂ ∧ EStamp e₂) :
    (Mid P L s.choice s₁.engine ∧ s₁.engine.tcb.Clear ∧ s₁.choice = s.choice ∧
      s₁.trace = s.trace) ∧ EStamp s₁.engine := by
  obtain ⟨ticked, e₁, e₂, clock, taken, yes, no⟩ := h
  obtain ⟨m₁, c₁⟩ := clock.mid mid clear st
  have st₁ := clock.stamp mid clear st
  have m₂ : (Mid P L s.choice e₂ ∧ (xs = [] → e₂.tcb.Clear)) ∧ EStamp e₂ := by
    cases xs with
    | nil =>
      simp only at taken
      rw [taken]
      exact ⟨⟨m₁, fun _ => c₁⟩, st₁⟩
    | cons x rest =>
      obtain ⟨r, more⟩ := taken
      have near := (clock.within mid clear st
        ((Engine.within_of_live (roomOf r).1).mono (by norm_num))).mono (show 1 ≤ 2 by norm_num)
      have words := (clock.words mid clear st
        ((Engine.wordsWithin_of_live (roomOf r).1 mid.carried).mono (by norm_num))).mono
          (show 1 ≤ 2 by norm_num)
      obtain ⟨m, st'⟩ := takes m₁ c₁ near words
        (clock_keeps_room (roomOf r).2 clock) st₁ more
      exact ⟨⟨m, fun e => by cases e⟩, st'⟩
  by_cases ran : ticked = true ∨ xs ≠ [] ∨ (s.owed = true ∧ e₂.WorkRoom engineReserve)
  · exact ((yes ran).2).mid m₂.1.1 m₂.2
  · obtain ⟨-, rfl⟩ := no ran
    simp only [not_or, ne_eq, Decidable.not_not] at ran
    exact ⟨⟨m₂.1.1, m₂.1.2 ran.2.1, rfl, rfl⟩, m₂.2⟩

theorem mem_pull {α : Type} {q tr : List α} {x : α}
    (h : x ∈ q.drop 1 ++ (tr ++ q.head?.toList)) : x ∈ q ++ tr := by
  cases q with
  | nil => simpa using h
  | cons y ys =>
    simp only [List.drop_succ_cons, List.drop_zero, List.head?_cons, Option.toList_some,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto

end Laws

/-- `Machines.Spec.Laws` for the TCP machine with the Rust reserve: the
trace records exactly what each step took and each pull gave, and the
invariant holds from the start and through every step and pull. So every
request given to IP names the connection and forbids fragmentation, and
every range of text given to the application is nonempty, within the
delivery limit and owns exactly its octets. -/
theorem shell_laws (src : IssSource) (start : Shell) : (shell src engineReserve start).Laws where
  init_trace := by
    rintro s ⟨-, -, -, -, -, -, -, -, -, trace, -, -⟩
    exact trace
  takeBelow := by
    rintro s now xs did s' ⟨s₁, -, rfl⟩
    rfl
  takeAbove := by
    rintro s now ws did s' ⟨s₁, -, rfl⟩
    rfl
  giveUp := by
    rintro s o s' ⟨-, rfl⟩
    rfl
  giveDown := by
    rintro s o s' ⟨-, rfl⟩
    rfl
  inv_init := by
    intro s init
    have stamp := init_estamp init
    obtain ⟨rfl, ⟨cfg, recovery, tcb⟩, valid, allowed, sized, ip, user, prev, -, trace,
      sendSize, receiveSize⟩ := init
    have wf : s.engine.tcb.Wf := by
      rw [tcb]
      exact initial_wf cfg recovery (tcb ▸ valid)
    refine ⟨⟨wf, fun old h => by rw [prev] at h; cases h⟩, ?_, sized, allowed,
      (fun old h => by rw [prev] at h; cases h), (fun old h => by rw [prev] at h; cases h), ?_, ?_,
      ?_, rfl, rfl, ?_, ?_, stamp, ?_, ?_, ?_, sendSize, receiveSize, ?_⟩
    · unfold Engine.Fits
      rw [ip, user, tcb]
      simp [initial]
    · rw [tcb]
      rfl
    · rw [tcb]
      rfl
    · rw [tcb]
      simp [initial, horizon]
    · rw [ip, trace]
      simp
    · rw [user, trace]
      simp
    · rw [tcb]
      exact initial_carried cfg recovery (tcb ▸ valid)
    · rw [tcb]
      exact ⟨by simp [initial], by simp [initial, largestWindow]⟩
    · rw [tcb]
      norm_num [initial, Tcb.Within, horizon]
    · rw [tcb]
      norm_num [initial, Tcb.WordsNear, Tcb.WordsBelow, largestWindow]
  inv_takeBelow := by
    intro s now xs did s' inv h
    have bounded := shell_bounded inv h
    obtain ⟨s₁, step, rfl⟩ := h
    obtain ⟨mid, clear⟩ := inv_mid inv
    obtain ⟨⟨m, c₁, choice, -⟩, stamp⟩ := step.mid mid clear (inv_stamp inv) (fun r => r)
      (fun m₁ _ near words free st ⟨_, take, more⟩ =>
        more.midBelow (take.mid m₁ near words free st) (take.stamp m₁ free st))
    exact inv_of_mid inv m c₁ choice bounded.1 rfl rfl stamp
  inv_takeAbove := by
    intro s now ws did s' inv h
    have bounded := shell_bounded_above inv h
    obtain ⟨s₁, step, rfl⟩ := h
    obtain ⟨mid, clear⟩ := inv_mid inv
    obtain ⟨⟨m, c₁, choice, -⟩, stamp⟩ := step.mid mid clear (inv_stamp inv)
      (fun r => ⟨r.1, r.2.2⟩)
      (fun m₁ c₁ near words free st ⟨_, take, more⟩ =>
        have k := more.midAbove (take.mid m₁ c₁ near words free st).1
          (take.mid m₁ c₁ near words free st).2 (take.stamp free st)
        ⟨k.1.1, k.2⟩)
    exact inv_of_mid inv m c₁ choice bounded.1 rfl rfl stamp
  inv_giveUp := by
    rintro ⟨e, c, owed, tr⟩ o s'
      ⟨wf, fits, sized, allowed, syn, saved, batch, deferred, now, pair, limit, down, up, stamp,
        carried, limits, within, sendSize, receiveSize, words⟩
      ⟨rfl, rfl⟩
    refine ⟨wf, ?_, sized, allowed, syn, saved, batch, deferred, now, pair, limit, down, ?_, stamp,
      carried, limits, within, sendSize, receiveSize, words⟩
    · unfold Engine.Fits at fits ⊢
      dsimp only at fits ⊢
      simp only [List.length_drop] at fits ⊢
      omega
    · intro u m
      dsimp only at m
      exact up u (mem_pull m)
  inv_giveDown := by
    rintro ⟨e, c, owed, tr⟩ o s'
      ⟨wf, fits, sized, allowed, syn, saved, batch, deferred, now, pair, limit, down, up, stamp,
        carried, limits, within, sendSize, receiveSize, words⟩
      ⟨rfl, rfl⟩
    refine ⟨wf, ?_, sized, allowed, syn, saved, batch, deferred, now, pair, limit, ?_, up, stamp,
      carried, limits, within, sendSize, receiveSize, words⟩
    · unfold Engine.Fits at fits ⊢
      dsimp only at fits ⊢
      simp only [List.length_drop] at fits ⊢
      omega
    · intro d m
      dsimp only at m
      exact down d (mem_pull m)
  guarantees := by
    rintro s ⟨-, -, -, -, -, -, -, -, -, -, -, down, up, -⟩
    exact ⟨fun u m => up u (List.mem_append_right _ m),
      fun d m => down d (List.mem_append_right _ m)⟩


#print axioms shell_laws

/-! ## E10 in every state the machine reaches -/

section Runs

open TcpSpec.Stamps (Stamped)

variable {src : IssSource} {start : Shell}

/-- E10 with the send-side invariant, in every state of every run of the
machine from its start, whatever segments arrive: it is part of `Inv`. -/
theorem shell_estamp (init : (shell src engineReserve start).init start) {s : Shell}
    (run : (shell src engineReserve start).Run start s) : EStamp s.engine :=
  inv_stamp (Spec.Laws.run_inv (shell_laws src start) ((shell_laws src start).inv_init init) run)

/-- Every reached shell state stays within three sequence cycles of the margin. -/
theorem shell_within (init : (shell src engineReserve start).init start) {s : Shell}
    (run : (shell src engineReserve start).Run start s) : s.engine.tcb.Within 3 :=
  (inv_mid (Spec.Laws.run_inv (shell_laws src start)
    ((shell_laws src start).inv_init init) run)).1.within

/-- The TCB of every state the machine reaches from its start is
`Stamped`, whatever segments arrive (Fable's round-11 finding 1: the shell
form of `Stamps.run_stamped`). -/
theorem shell_stamped (init : (shell src engineReserve start).init start) {s : Shell}
    (run : (shell src engineReserve start).Run start s) : Stamped s.engine.tcb :=
  (shell_estamp init run).1.1

/-- Spec issue E10 in every state the machine reaches from its start: a
timestamp record at or below SND.UNA exists only while SND.UNA = SND.NXT,
and every record above SND.UNA is the end of a retransmission-queue entry
(RFC 7323 section 4, RFC 6298 section 3). These are `Rel.stale` and
the left-to-right half of `SentView.stamps`. -/
theorem shell_stamps (init : (shell src engineReserve start).init start) {s : Shell}
    (run : (shell src engineReserve start).Run start s) :
    (∀ h ∈ s.engine.tcb.tsHistory, h.2.2 ≤ s.engine.tcb.sndUna →
        s.engine.tcb.sndUna = s.engine.tcb.sndNext) ∧
      (∀ h ∈ s.engine.tcb.tsHistory, s.engine.tcb.sndUna < h.2.2 →
        ∃ x ∈ s.engine.tcb.outstanding, h.2.2 = x.start + x.length) :=
  ⟨(shell_stamped init run).stale, (shell_stamped init run).keyedEnd⟩

end Runs

#print axioms shell_stamps

end TcpSpec
