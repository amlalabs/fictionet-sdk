module

public import TimersSpec.Runs
public import TimersSpec.Backoff

@[expose] public section

/-!
Work of the executable timer table, in list-cell visits and key/deadline
comparisons. A comparison of keys is one operation in this model; the key
type's comparison implementation has its own cost. Arithmetic on tick values
is a scalar operation. These are spec costs, not a rustc instruction bound.
The charge includes the length scan in arm, the complete filter, and the
insertion scan. In particular, replacing a timer is not charged as one event.
-/

namespace TimersSpec
namespace Work

open TimerTable

/-- A multiplication-based power evaluator takes at most sixteen rounds in
the saturated DHCP schedule. This is an exact arithmetic shortcut, not a
limit on retries or elapsed time. -/
def doublingRounds (initial k : Nat) : Nat := if initial = 0 then 0 else min k 16

theorem doublingRounds_bound (initial k : Nat) : doublingRounds initial k ≤ 16 := by
  unfold doublingRounds
  split
  · omega
  · exact Nat.min_le_right _ _

theorem dhcp_delay_agrees (rate : TickRate) (initial k : Nat) (jitter : Fin 2001) :
    Dhcp.retransmitDelay rate initial k jitter =
      rate.ms (min (initial * 2 ^ k) 64000 - 1000 + jitter.val) := by
  rw [Dhcp.retransmitDelay, Dhcp.cappedBase_eq]

variable {K : Type} [DecidableEq K]

def find (key : K) : List (Timer K) → Nat
  | [] => 1
  | timer :: rest => 1 + if timer.key = key then 0 else find key rest

def insert (cmp : K → K → Ordering) (timer : Timer K) : List (Timer K) → Nat
  | [] => 1
  | head :: rest => 1 + if Timer.Before cmp timer head then 0 else insert cmp timer rest

theorem find_bound (key : K) (timers : List (Timer K)) :
    find key timers ≤ timers.length + 1 := by
  induction timers with
  | nil => simp [find]
  | cons head rest ih => simp only [find, List.length_cons]; split <;> omega

omit [DecidableEq K] in
theorem insert_bound (cmp : K → K → Ordering) (timer : Timer K)
    (timers : List (Timer K)) : insert cmp timer timers ≤ timers.length + 1 := by
  induction timers with
  | nil => simp [insert]
  | cons head rest ih => simp only [insert, List.length_cons]; split <;> omega

/-- Every branch is the branch in `TimerTable.arm`. The length pass is
charged even when short-circuiting the guard would allow it to be skipped. -/
def arm (cmp : K → K → Ordering) (table : TimerTable K) (key : K) (due : Nat) : Nat :=
  find key table.timers + table.timers.length + 2 +
    if (deadline table key).isSome || decide (table.timers.length < table.capacity) then
      table.timers.length + 1 + insert cmp ⟨key, due⟩ (withoutKey key table.timers)
    else 0

theorem arm_bound (cmp : K → K → Ordering) (table : TimerTable K) (key : K) (due : Nat) :
    arm cmp table key due ≤ 4 * table.timers.length + 5 := by
  have search := find_bound key table.timers
  have insertion := insert_bound cmp ⟨key, due⟩ (withoutKey key table.timers)
  have filtered : (withoutKey key table.timers).length ≤ table.timers.length :=
    List.length_filter_le _ _
  unfold arm
  split <;> omega

/-- Cost of the actual state-changing evaluator in `TimersSpec.step`. A
cancel visits every row. A pop inspects only the head, including refusal. -/
def step (cmp : K → K → Ordering) (table : TimerTable K) : Op K → Nat
  | .arm key due => arm cmp table key due
  | .cancel _ => table.timers.length + 1
  | .popDue _ => 2

/-- A cost-labelled step retains the original evaluator's exact result. -/
def Transition (cmp : K → K → Ordering) (before : TimerTable K) (op : Op K)
    (after : TimerTable K) (cost : Nat) : Prop :=
  after = TimersSpec.step cmp before op ∧ cost = step cmp before op

theorem step_bound (cmp : K → K → Ordering) (table : TimerTable K) (op : Op K) {capacity : Nat}
    (bounded : table.timers.length ≤ capacity) : step cmp table op ≤ 4 * capacity + 5 := by
  cases op with
  | arm key due => have := arm_bound cmp table key due; change arm cmp table key due ≤ _; omega
  | cancel key => change table.timers.length + 1 ≤ _; omega
  | popDue now => change 2 ≤ _; omega

theorem transition_bound {cmp : K → K → Ordering} {before after : TimerTable K}
    {op : Op K} {cost capacity : Nat} (transition : Transition cmp before op after cost)
    (bounded : before.timers.length ≤ capacity) : cost ≤ 4 * capacity + 5 := by
  rw [transition.2]
  exact step_bound cmp before op bounded

def run (cmp : K → K → Ordering) (table : TimerTable K) : List (Op K) → Nat
  | [] => 0
  | op :: rest => step cmp table op + run cmp (TimersSpec.step cmp table op) rest

theorem run_bound {cmp : K → K → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (table : TimerTable K) (valid : table.Valid cmp) (ops : List (Op K)) :
    run cmp table ops ≤ ops.length * (4 * table.capacity + 5) := by
  induction ops generalizing table with
  | nil => simp [run]
  | cons op rest ih =>
    have tail := ih (TimersSpec.step cmp table op) (step_valid valid op)
    rw [step_capacity] at tail
    have head := step_bound cmp table op valid.2.2
    change step cmp table op + run cmp (TimersSpec.step cmp table op) rest ≤
      (rest.length + 1) * (4 * table.capacity + 5)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- No history-dependent work: every run from empty costs at most the
number of calls times a constant determined by the configured capacity. -/
theorem every_schedule {cmp : K → K → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (capacity : Nat) (ops : List (Op K)) :
    run cmp (empty capacity) ops ≤ ops.length * (4 * capacity + 5) :=
  run_bound _ (empty_valid capacity) ops

#print axioms dhcp_delay_agrees
#print axioms every_schedule

end Work
end TimersSpec
