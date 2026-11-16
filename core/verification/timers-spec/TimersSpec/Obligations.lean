import TimersSpec.Table

/-!
# What an implementation of the table must prove

An implementation is a state type and its operations, each returning
`none` when it fails (a panic, an overflow, a bad index, a loop that does not
end). `view` reads the timers a state holds. `Inv` is what every state the
operations produce satisfies; `new` must produce one, so `Inv` cannot be so
strong that no state has it.

Each operation must succeed on every state satisfying `Inv`, for every key and
every time, and agree with the spec on the new state and on what it returns.
What an operation returns is compared directly, so `view` cannot hide a wrong
answer.

`cmp` is the key order. Rust's `Ord` documents that it is a total order; the
two laws below are that documentation, and the caller of a table supplies
them for its key type. They are not a property the table proves.
-/

namespace TimersSpec

open TimerTable

/-- A timer table implementation with capacity `capacity`, keys `K`, and
times `Time` read as ticks by `ticks`. -/
structure Implementation (K : Type) where
  State : Type
  Time : Type
  ticks : Time → Nat
  capacity : Nat
  new : Option State
  arm : State → K → Time → Option (State × ArmOutcome)
  cancel : State → K → Option State
  deadline : State → K → Option (Option Time)
  nextDeadline : State → Option (Option Time)
  popDue : State → Time → Option (State × Option (K × Time))
  view : State → TimerTable K
  Inv : State → Prop

/-- The obligations. Each field is one translated function's theorem. -/
structure RequiredRefinement {K : Type} [DecidableEq K] (cmp : K → K → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (i : Implementation K) : Prop where
  /-- `new` gives an empty table of the declared capacity. -/
  new_refines : ∃ s, i.new = some s ∧ i.Inv s ∧ i.view s = empty i.capacity
  /-- The state holds a valid table of the declared capacity. -/
  view_valid : ∀ s, i.Inv s → (i.view s).Valid cmp ∧ (i.view s).capacity = i.capacity
  /-- `arm` sets or replaces a deadline, or reports `full` and changes nothing. -/
  arm_refines : ∀ s k d, i.Inv s → ∃ s' o, i.arm s k d = some (s', o) ∧ i.Inv s' ∧
    (i.view s', o) = arm cmp (i.view s) k (i.ticks d)
  /-- `cancel` removes the key's timer. -/
  cancel_refines : ∀ s k, i.Inv s → ∃ s', i.cancel s k = some s' ∧ i.Inv s' ∧
    i.view s' = cancel (i.view s) k
  /-- `deadline` reads the key's deadline. -/
  deadline_refines : ∀ s k, i.Inv s → ∃ r, i.deadline s k = some r ∧
    r.map i.ticks = deadline (i.view s) k
  /-- `nextDeadline` reads the earliest deadline. -/
  nextDeadline_refines : ∀ s, i.Inv s → ∃ r, i.nextDeadline s = some r ∧ r.map i.ticks = nextDeadline (i.view s)
  /-- `popDue` removes and returns the first due timer in firing order. -/
  popDue_refines : ∀ s now, i.Inv s → ∃ s' r, i.popDue s now = some (s', r) ∧ i.Inv s' ∧
    i.view s' = (popDue (i.view s) (i.ticks now)).1 ∧
    r.map (fun e => (Timer.mk e.1 (i.ticks e.2))) = (popDue (i.view s) (i.ticks now)).2

end TimersSpec
