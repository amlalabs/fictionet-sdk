module

public import TimersSpec.Obligations

@[expose] public section

/-!
# Runs of the timer table

What holds for every sequence of calls on a table, whatever keys, deadlines
and times the caller passes.

* Memory: a table that starts empty never holds more than its capacity
  (`run_bounded`), and its capacity never changes (`run_capacity`). The same
  holds for every state an implementation that meets `RequiredRefinement`
  can be brought to (`RequiredRefinement.reaches_bounded`).
* Refinement: every state such an implementation reaches is a state the
  table reaches under the same calls (`RequiredRefinement.reaches`), and a
  run of the row API is a run of the key API (`rowRun_refines`,
  `RequiredRowRefinement.reaches`).
* Progress: a pending timer whose deadline has come is returned by the next
  `popDue`, which shrinks the table (`popDue_due`). Popping at one time
  `len t` times leaves nothing due (`drain_quiet`). A refused `arm` is not
  refused for good: the table holds a timer, and once its deadline comes and
  it is popped, or once any pending timer is cancelled, the same `arm` is
  accepted (`full_then_pop_arms`, `full_then_cancel_arms`). No call of an
  implementation fails on a state it reaches (`RequiredRefinement.reaches_total`).
-/

namespace TimersSpec

open TimerTable

/-- One call a caller can make that changes a table. -/
inductive Op (K : Type) where
  | arm (k : K) (d : Nat)
  | cancel (k : K)
  | popDue (now : Nat)

section Runs

variable {K : Type} [DecidableEq K]

/-- The table after one call. -/
def step (cmp : K → K → Ordering) (t : TimerTable K) : Op K → TimerTable K
  | .arm k d => (arm cmp t k d).1
  | .cancel k => cancel t k
  | .popDue now => (popDue t now).1

/-- The table after a sequence of calls. -/
def run (cmp : K → K → Ordering) (t : TimerTable K) (ops : List (Op K)) : TimerTable K :=
  ops.foldl (step cmp) t

theorem run_snoc (cmp : K → K → Ordering) (t : TimerTable K) (ops : List (Op K)) (op : Op K) :
    run cmp t (ops ++ [op]) = step cmp (run cmp t ops) op := by
  simp [run, List.foldl_append]

theorem arm_capacity (cmp : K → K → Ordering) (t : TimerTable K) (k : K) (d : Nat) :
    (arm cmp t k d).1.capacity = t.capacity := by
  unfold arm; split <;> rfl

omit [DecidableEq K] in
theorem popDue_capacity (t : TimerTable K) (now : Nat) :
    (popDue t now).1.capacity = t.capacity := by
  unfold popDue
  split
  · split <;> rfl
  · rfl

/-- No call changes the capacity. -/
theorem step_capacity (cmp : K → K → Ordering) (t : TimerTable K) (op : Op K) :
    (step cmp t op).capacity = t.capacity := by
  cases op with
  | arm k d => exact arm_capacity cmp t k d
  | cancel k => rfl
  | popDue now => exact popDue_capacity t now

theorem run_capacity (cmp : K → K → Ordering) (t : TimerTable K) (ops : List (Op K)) :
    (run cmp t ops).capacity = t.capacity := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih =>
    show (run cmp (step cmp t op) ops).capacity = t.capacity
    rw [ih, step_capacity]

variable {cmp : K → K → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

/-- Every call keeps the table valid. -/
theorem step_valid {t : TimerTable K} (hv : t.Valid cmp) (op : Op K) :
    (step cmp t op).Valid cmp := by
  cases op with
  | arm k d => exact arm_valid hv k d
  | cancel k => exact cancel_valid hv k
  | popDue now => exact popDue_valid hv now

theorem run_valid {t : TimerTable K} (hv : t.Valid cmp) (ops : List (Op K)) :
    (run cmp t ops).Valid cmp := by
  induction ops generalizing t with
  | nil => exact hv
  | cons op ops ih => exact ih (step_valid hv op)

/-- Memory bound. Whatever the caller asks, in any order, a table that
started empty holds at most `capacity` timers. -/
theorem run_bounded (capacity : Nat) (ops : List (Op K)) :
    len (run cmp (empty capacity) ops) ≤ capacity := by
  have hv := run_valid (cmp := cmp) (empty_valid capacity) ops
  have hc := run_capacity cmp (empty capacity : TimerTable K) ops
  have := hv.2.2
  rw [hc] at this
  exact this

/-! ## Progress -/

omit [DecidableEq K] in
/-- A timer whose deadline has come is returned by `popDue`, and the table
holds one timer fewer. -/
theorem popDue_due {t : TimerTable K} {m now : Nat} (h : nextDeadline t = some m)
    (due : m ≤ now) :
    ∃ t' e, popDue t now = (t', some e) ∧ e.deadline = m ∧ len t' + 1 = len t := by
  unfold nextDeadline at h
  cases hl : t.timers with
  | nil => rw [hl] at h; simp at h
  | cons a as =>
    rw [hl] at h
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h
    refine ⟨{ t with timers := as }, a, ?_, h, ?_⟩
    · unfold popDue
      rw [hl]
      simp [h, due]
    · simp [len, hl]

/-- `popDue` at `now`, `n` times over. -/
def drain (now : Nat) : Nat → TimerTable K → TimerTable K
  | 0, t => t
  | n + 1, t => drain now n (popDue t now).1

omit [DecidableEq K] [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem drain_of_quiet {t : TimerTable K} {now : Nat} (h : (popDue t now).2 = none)
    (hv : t.Valid cmp) (n : Nat) : drain now n t = t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : popDue t now = ((popDue t now).1, none) := by rw [← h]
    have := (popDue_none hv he).1
    show drain now n (popDue t now).1 = t
    rw [this]
    exact ih

omit [DecidableEq K] [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- Draining ends. After as many pops at `now` as the table held timers, no
timer left is due at `now`. -/
theorem drain_quiet {t : TimerTable K} (hv : t.Valid cmp) (now : Nat) :
    ∀ e ∈ (drain now (len t) t).timers, now < e.deadline := by
  generalize hn : len t = n
  induction n generalizing t with
  | zero =>
    intro e he
    have : t.timers = [] := List.eq_nil_of_length_eq_zero hn
    simp [drain, this] at he
  | succ n ih =>
    cases hp : (popDue t now).2 with
    | none =>
      have he : popDue t now = ((popDue t now).1, none) := by rw [← hp]
      rw [drain_of_quiet hp hv]
      exact (popDue_none hv he).2
    | some a =>
      have he : popDue t now = ((popDue t now).1, some a) := by rw [← hp]
      have hs := (popDue_some he).1
      have hl : len (popDue t now).1 = n := by
        have : t.timers.length = n + 1 := hn
        rw [hs, List.length_cons] at this
        exact Nat.succ.inj this
      exact ih (popDue_valid hv now) hl

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- A refused `arm` is not refused for good. The full table holds a timer;
once the first deadline has come, popping it makes room and the same `arm`
is accepted. -/
theorem full_then_pop_arms {t : TimerTable K} (hv : t.Valid cmp) (pos : 0 < t.capacity)
    {k : K} {d : Nat} (h : (arm cmp t k d).2 = .full) :
    ∃ m, nextDeadline t = some m ∧
      ∀ now, m ≤ now → (arm cmp (popDue t now).1 k d).2 = .armed := by
  have hf := (arm_full_iff k d).mp h
  cases hl : t.timers with
  | nil =>
    have := hf.2
    rw [hl] at this
    exact absurd this (Nat.not_le.mpr pos)
  | cons a as =>
    refine ⟨a.deadline, by simp [nextDeadline, hl], fun now due => ?_⟩
    have hp : (popDue t now).1 = { t with timers := as } := by
      unfold popDue
      rw [hl]
      simp [due]
    rw [hp]
    cases ho : (arm cmp { t with timers := as } k d).2 with
    | armed => rfl
    | full =>
      have hf' := ((arm_full_iff k d).mp ho).2
      have hc := hv.2.2
      rw [hl, List.length_cons] at hc
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hc) (Nat.not_lt.mpr hf')

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- Cancelling any pending timer also makes room for a refused `arm`. -/
theorem full_then_cancel_arms {t : TimerTable K} (hv : t.Valid cmp) {k j : K} {d x : Nat}
    (pending : deadline t j = some x) :
    (arm cmp (cancel t j) k d).2 = .armed := by
  cases ho : (arm cmp (cancel t j) k d).2 with
  | armed => rfl
  | full =>
    have hf := ((arm_full_iff k d).mp ho).2
    have hm := (deadline_eq_some_iff hv j x).mp pending
    have hlen := length_withoutKey hm hv.2.1
    have hc := hv.2.2
    have hf' : t.capacity ≤ (withoutKey j t.timers).length := hf
    omega

end Runs

/-! ## Implementations -/

section Implementations

variable {K : Type} [DecidableEq K]

/-- The states the calls of an implementation can bring it to from `new`. -/
inductive Implementation.Reaches (i : Implementation K) : i.State → Prop
  | new {s : i.State} : i.new = some s → Reaches i s
  | arm {s s' : i.State} {k : K} {d : i.Time} {o : ArmOutcome} :
      Reaches i s → i.arm s k d = some (s', o) → Reaches i s'
  | cancel {s s' : i.State} {k : K} : Reaches i s → i.cancel s k = some s' → Reaches i s'
  | popDue {s s' : i.State} {now : i.Time} {r : Option (K × i.Time)} :
      Reaches i s → i.popDue s now = some (s', r) → Reaches i s'

variable {cmp : K → K → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
  {capacity : Nat} {i : Implementation K}

/-- Refinement. Every state an implementation reaches satisfies its invariant
and holds a table the spec reaches from the empty table. -/
theorem RequiredRefinement.reaches (r : RequiredRefinement cmp capacity i) {s : i.State}
    (h : i.Reaches s) :
    i.Inv s ∧ ∃ ops : List (Op K), i.view s = run cmp (empty capacity) ops := by
  induction h with
  | new hn =>
    obtain ⟨s0, h0, inv, view⟩ := r.new_refines
    rw [h0] at hn
    cases hn
    exact ⟨inv, [], view⟩
  | @arm s s' k d o _ ha ih =>
    obtain ⟨inv, ops, view⟩ := ih
    obtain ⟨s'', o', h', inv', eq⟩ := r.arm_refines s k d inv
    rw [h'] at ha
    cases ha
    refine ⟨inv', ops ++ [.arm k (i.ticks d)], ?_⟩
    rw [run_snoc, ← view]
    exact congrArg Prod.fst eq
  | @cancel s s' k _ hc ih =>
    obtain ⟨inv, ops, view⟩ := ih
    obtain ⟨s'', h', inv', eq⟩ := r.cancel_refines s k inv
    rw [h'] at hc
    cases hc
    refine ⟨inv', ops ++ [.cancel k], ?_⟩
    rw [run_snoc, ← view]
    exact eq
  | @popDue s s' now out _ hp ih =>
    obtain ⟨inv, ops, view⟩ := ih
    obtain ⟨s'', out', h', inv', eq, _⟩ := r.popDue_refines s now inv
    rw [h'] at hp
    cases hp
    refine ⟨inv', ops ++ [.popDue (i.ticks now)], ?_⟩
    rw [run_snoc, ← view]
    exact eq

/-- Memory bound for implementations: no reachable state holds more than
the caller's capacity. -/
theorem RequiredRefinement.reaches_bounded (r : RequiredRefinement cmp capacity i)
    {s : i.State} (h : i.Reaches s) : len (i.view s) ≤ capacity := by
  obtain ⟨_, ops, view⟩ := r.reaches h
  rw [view]
  exact run_bounded capacity ops

/-- No call fails on a reachable state. -/
theorem RequiredRefinement.reaches_total (r : RequiredRefinement cmp capacity i)
    {s : i.State} (h : i.Reaches s) :
    (∀ k d, (i.arm s k d).isSome) ∧ (∀ k, (i.cancel s k).isSome) ∧
      (∀ now, (i.popDue s now).isSome) ∧ (i.len s).isSome ∧
      (∀ k, (i.deadline s k).isSome) ∧ (i.nextDeadline s).isSome := by
  have inv := (r.reaches h).1
  refine ⟨fun k d => ?_, fun k => ?_, fun now => ?_, ?_, fun k => ?_, ?_⟩
  · obtain ⟨_, _, h', _⟩ := r.arm_refines s k d inv; simp [h']
  · obtain ⟨_, h', _⟩ := r.cancel_refines s k inv; simp [h']
  · obtain ⟨_, _, h', _⟩ := r.popDue_refines s now inv; simp [h']
  · simp [r.len_refines s inv]
  · obtain ⟨_, h', _⟩ := r.deadline_refines s k inv; simp [h']
  · obtain ⟨_, h', _⟩ := r.nextDeadline_refines s inv; simp [h']

end Implementations

/-! ## The row API is the key API with a row check -/

/-- The table after one call of the row API. -/
def rowStep (rows : Nat) (t : TimerTable Nat) : Op Nat → TimerTable Nat
  | .arm row d => (rowArm rows t row d).1
  | .cancel row => cancel t row
  | .popDue now => (popDue t now).1

/-- The table after a sequence of row calls. -/
def rowRun (rows : Nat) (t : TimerTable Nat) (ops : List (Op Nat)) : TimerTable Nat :=
  ops.foldl (rowStep rows) t

/-- A row call is the same call on the key table, or does nothing. -/
theorem rowStep_refines (rows : Nat) (t : TimerTable Nat) (op : Op Nat) :
    rowStep rows t op = step compare t op ∨ rowStep rows t op = t := by
  cases op with
  | arm row d =>
    by_cases h : row < rows
    · left; simp [rowStep, step, rowArm, h]
    · right; simp [rowStep, rowArm, h]
  | cancel row => exact .inl rfl
  | popDue now => exact .inl rfl

/-- Refinement of the key API by the row API: every run of row calls is a
run of key calls. -/
theorem rowRun_refines (rows : Nat) (t : TimerTable Nat) (ops : List (Op Nat)) :
    ∃ ops', rowRun rows t ops = run compare t ops' := by
  induction ops generalizing t with
  | nil => exact ⟨[], rfl⟩
  | cons op ops ih =>
    rcases rowStep_refines rows t op with h | h
    · obtain ⟨ops', eq⟩ := ih (step compare t op)
      refine ⟨op :: ops', ?_⟩
      show rowRun rows (rowStep rows t op) ops = run compare (step compare t op) ops'
      rw [h, eq]
    · obtain ⟨ops', eq⟩ := ih t
      refine ⟨ops', ?_⟩
      show rowRun rows (rowStep rows t op) ops = run compare t ops'
      rw [h, eq]

/-- Memory bound for the row API. -/
theorem rowRun_bounded (rows capacity : Nat) (ops : List (Op Nat)) :
    len (rowRun rows (empty capacity) ops) ≤ capacity := by
  obtain ⟨ops', eq⟩ := rowRun_refines rows (empty capacity) ops
  rw [eq]
  exact run_bounded capacity ops'

/-- The states the calls of a row implementation can bring it to. -/
inductive RowImplementation.Reaches (i : RowImplementation) : i.State → Prop
  | new {s : i.State} : i.new = some s → Reaches i s
  | default {s : i.State} : i.default = some s → Reaches i s
  | arm {s s' : i.State} {k : i.Index} {d : i.Time} {o : RowArmOutcome} :
      Reaches i s → i.arm s k d = some (s', o) → Reaches i s'
  | cancel {s s' : i.State} {k : i.Index} : Reaches i s → i.cancel s k = some s' → Reaches i s'
  | popDue {s s' : i.State} {now : i.Time} {r : Option (i.Index × i.Time)} :
      Reaches i s → i.popDue s now = some (s', r) → Reaches i s'

/-- Refinement and memory bound for row implementations: every reachable
state satisfies the invariant, holds a table the key API reaches from the
empty table, and holds at most `capacity` timers. -/
theorem RequiredRowRefinement.reaches {rows capacity inputLimit : Nat} {i : RowImplementation}
    (r : RequiredRowRefinement rows capacity inputLimit i) {s : i.State} (h : i.Reaches s) :
    i.Inv s ∧ (∃ ops : List (Op Nat), i.view s = run compare (empty capacity) ops) ∧
      len (i.view s) ≤ capacity := by
  have key : i.Inv s ∧ ∃ ops : List (Op Nat), i.view s = rowRun rows (empty capacity) ops := by
    induction h with
    | new hn =>
      obtain ⟨s0, h0, inv, view⟩ := r.new_refines
      rw [h0] at hn
      cases hn
      exact ⟨inv, [], view⟩
    | default hn =>
      obtain ⟨s0, h0, inv, view⟩ := r.default_refines
      rw [h0] at hn
      cases hn
      exact ⟨inv, [], view⟩
    | @arm s s' k d o _ ha ih =>
      obtain ⟨inv, ops, view⟩ := ih
      obtain ⟨s'', o', h', inv', eq⟩ := r.arm_refines s k d inv
      rw [h'] at ha
      cases ha
      refine ⟨inv', ops ++ [.arm (i.index k) (i.ticks d)], ?_⟩
      simp only [rowRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [show List.foldl (rowStep rows) (empty capacity) ops = i.view s from view.symm]
      exact congrArg Prod.fst eq
    | @cancel s s' k _ hc ih =>
      obtain ⟨inv, ops, view⟩ := ih
      obtain ⟨s'', h', inv', eq⟩ := r.cancel_refines s k inv
      rw [h'] at hc
      cases hc
      refine ⟨inv', ops ++ [.cancel (i.index k)], ?_⟩
      simp only [rowRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [show List.foldl (rowStep rows) (empty capacity) ops = i.view s from view.symm]
      exact eq
    | @popDue s s' now out _ hp ih =>
      obtain ⟨inv, ops, view⟩ := ih
      obtain ⟨s'', out', h', inv', eq, _⟩ := r.popDue_refines s now inv
      rw [h'] at hp
      cases hp
      refine ⟨inv', ops ++ [.popDue (i.ticks now)], ?_⟩
      simp only [rowRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [show List.foldl (rowStep rows) (empty capacity) ops = i.view s from view.symm]
      exact eq
  obtain ⟨inv, ops, view⟩ := key
  obtain ⟨ops', eq⟩ := rowRun_refines rows (empty capacity) ops
  refine ⟨inv, ⟨ops', view.trans eq⟩, ?_⟩
  rw [view]
  exact rowRun_bounded rows capacity ops

end TimersSpec
