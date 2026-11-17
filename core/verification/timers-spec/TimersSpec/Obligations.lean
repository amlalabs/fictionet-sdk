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

Two things are the caller's, not the implementation's:

* The capacity. `RequiredRefinement cmp capacity i` is for the capacity the
  caller asks for; `new` must give an empty table of exactly that size. A
  table whose size is a type parameter (Rust's `const N: usize`) is a family
  of implementations, one per size. `RequiredRefinementAtEveryCapacity`
  asks it for every size a 32-bit `usize` holds with an independent key
  domain. `RequiredRowRefinement` separately specifies row-index APIs over
  every machine index, including invalid rows, with independent row count
  and timer capacity. `RequiredRowKeysRefinementAtEveryCapacity` is the
  earlier restricted contract; it does not prove that public row API.
* The clock. Times are the world clock's `u64` ticks: `ticks` must read
  distinct times as distinct tick counts and reach every count below
  `tickLimit`. A `Time` that cannot tell two deadlines apart fails this.

`cmp` is the key order. Rust's `Ord` documents that it is a total order; the
two laws below are that documentation, and the caller of a table supplies
them for its key type. They are not a property the table proves.
-/

namespace TimersSpec

open TimerTable

/-- Times are `u64` ticks of the world clock: every count below `2^64`. -/
def tickLimit : Nat := 2 ^ 64

/-- Every capacity a 32-bit `usize` holds is below this. -/
def capacityLimit : Nat := 2 ^ 32

/-- A timer table implementation with keys `K` and times `Time` read as
ticks by `ticks`. -/
structure Implementation (K : Type) where
  State : Type
  Time : Type
  ticks : Time → Nat
  new : Option State
  arm : State → K → Time → Option (State × ArmOutcome)
  cancel : State → K → Option State
  len : State → Option Nat
  deadline : State → K → Option (Option Time)
  nextDeadline : State → Option (Option Time)
  popDue : State → Time → Option (State × Option (K × Time))
  view : State → TimerTable K
  Inv : State → Prop

/-- The obligations of an implementation holding `capacity` timers. Each
field after the two clock fields is one translated function's theorem. -/
structure RequiredRefinement {K : Type} [DecidableEq K] (cmp : K → K → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (capacity : Nat) (i : Implementation K) : Prop where
  /-- Distinct times are distinct ticks. -/
  ticks_injective : ∀ a b, i.ticks a = i.ticks b → a = b
  /-- The times are exactly the `u64` tick counts. -/
  ticks_range : ∀ n, n < tickLimit ↔ ∃ t, i.ticks t = n
  /-- `new` gives an empty table of the caller's capacity. -/
  new_refines : ∃ s, i.new = some s ∧ i.Inv s ∧ i.view s = empty capacity
  /-- The state holds a valid table of the caller's capacity. -/
  view_valid : ∀ s, i.Inv s → (i.view s).Valid cmp ∧ (i.view s).capacity = capacity
  /-- `arm` sets or replaces a deadline, or reports `full` and changes nothing. -/
  arm_refines : ∀ s k d, i.Inv s → ∃ s' o, i.arm s k d = some (s', o) ∧ i.Inv s' ∧
    (i.view s', o) = arm cmp (i.view s) k (i.ticks d)
  /-- `cancel` removes the key's timer. -/
  cancel_refines : ∀ s k, i.Inv s → ∃ s', i.cancel s k = some s' ∧ i.Inv s' ∧
    i.view s' = cancel (i.view s) k
  /-- `len` counts the timers. -/
  len_refines : ∀ s, i.Inv s → i.len s = some (len (i.view s))
  /-- `deadline` reads the key's deadline. -/
  deadline_refines : ∀ s k, i.Inv s → ∃ r, i.deadline s k = some r ∧
    r.map i.ticks = deadline (i.view s) k
  /-- `nextDeadline` reads the earliest deadline. -/
  nextDeadline_refines : ∀ s, i.Inv s → ∃ r, i.nextDeadline s = some r ∧
    r.map i.ticks = nextDeadline (i.view s)
  /-- `popDue` removes and returns the first due timer in firing order. -/
  popDue_refines : ∀ s now, i.Inv s → ∃ s' r, i.popDue s now = some (s', r) ∧ i.Inv s' ∧
    i.view s' = (popDue (i.view s) (i.ticks now)).1 ∧
    r.map (fun e => (Timer.mk e.1 (i.ticks e.2))) = (popDue (i.view s) (i.ticks now)).2

/-- What `fictionet_core`'s table proves: `impl N` is the table of size `N`,
keyed by the rows `0..N` of an `N`-row `core::Table` in ascending order, and
it meets the obligations at every size a 32-bit `usize` holds. An engine
keeps each entry in a row and its timer under that row, so equal deadlines
fire in row order; it uses `RequiredRefinement compare N (impl N)`. With as
many keys as slots, `arm` never reports `full`: the bound on entries is the
row table's. -/
def RequiredRowKeysRefinementAtEveryCapacity (impl : (N : Nat) → Implementation (Fin N)) : Prop :=
  ∀ N, N < capacityLimit → RequiredRefinement (compare : Fin N → Fin N → Ordering) N (impl N)

/-- The generic table obligation keeps its key domain independent of its
capacity. In particular, a new key can be refused by a full table. A row
timer implementation proves the separate row interface below. -/
def RequiredRefinementAtEveryCapacity {K : Type} [DecidableEq K]
    (cmp : K → K → Ordering) [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (impl : Nat → Implementation K) : Prop :=
  ∀ capacity, capacity < capacityLimit → RequiredRefinement cmp capacity (impl capacity)

/-- Public row arming distinguishes an invalid row from an exhausted timer
capacity. Both refusals leave every deadline unchanged. -/
inductive RowArmOutcome where
  | armed
  | full (row : Nat)
  | outOfRange (row : Nat)
  deriving DecidableEq, Repr

/-- The public row API. `Index` is the implementation's complete machine
index type; no `Fin rows` adapter excludes invalid public inputs. -/
structure RowImplementation where
  State : Type
  Index : Type
  index : Index → Nat
  Time : Type
  ticks : Time → Nat
  new : Option State
  default : Option State
  arm : State → Index → Time → Option (State × RowArmOutcome)
  cancel : State → Index → Option State
  len : State → Option Nat
  isEmpty : State → Option Bool
  deadline : State → Index → Option (Option Time)
  nextDeadline : State → Option (Option Time)
  popDue : State → Time → Option (State × Option (Index × Time))
  view : State → TimerTable Nat
  Inv : State → Prop

/-- The row domain and the timer capacity are independent. A valid row
that lacks a timer is refused as full exactly when capacity is exhausted;
an out-of-range row is always distinguished, including at zero capacity. -/
def rowArm (rows : Nat) (t : TimerTable Nat) (row deadline : Nat) :
    TimerTable Nat × RowArmOutcome :=
  if row < rows then
    let result := arm compare t row deadline
    (result.1, match result.2 with | .armed => .armed | .full => .full row)
  else (t, .outOfRange row)

/-- Refinement over every machine index, including all out-of-range rows.
`inputLimit` is the machine's usize range, independently of both capacities.
The view contains only allocated row numbers, in deadline then row order. -/
structure RequiredRowRefinement (rows capacity inputLimit : Nat) (i : RowImplementation) : Prop where
  index_injective : ∀ a b, i.index a = i.index b → a = b
  index_range : ∀ n, n < inputLimit ↔ ∃ k, i.index k = n
  ticks_injective : ∀ a b, i.ticks a = i.ticks b → a = b
  ticks_range : ∀ n, n < tickLimit ↔ ∃ t, i.ticks t = n
  new_refines : ∃ s, i.new = some s ∧ i.Inv s ∧ i.view s = empty capacity
  default_refines : ∃ s, i.default = some s ∧ i.Inv s ∧ i.view s = empty capacity
  view_valid : ∀ s, i.Inv s → (i.view s).Valid compare ∧
    (i.view s).capacity = capacity ∧ ∀ e ∈ (i.view s).timers, e.key < rows
  arm_refines : ∀ s k d, i.Inv s → ∃ s' o, i.arm s k d = some (s', o) ∧ i.Inv s' ∧
    (i.view s', o) = rowArm rows (i.view s) (i.index k) (i.ticks d)
  cancel_refines : ∀ s k, i.Inv s → ∃ s', i.cancel s k = some s' ∧ i.Inv s' ∧
    i.view s' = cancel (i.view s) (i.index k)
  len_refines : ∀ s, i.Inv s → i.len s = some (len (i.view s))
  isEmpty_refines : ∀ s, i.Inv s → i.isEmpty s = some (decide (len (i.view s) = 0))
  deadline_refines : ∀ s k, i.Inv s → ∃ r, i.deadline s k = some r ∧
    r.map i.ticks = deadline (i.view s) (i.index k)
  nextDeadline_refines : ∀ s, i.Inv s → ∃ r, i.nextDeadline s = some r ∧
    r.map i.ticks = nextDeadline (i.view s)
  popDue_refines : ∀ s now, i.Inv s → ∃ s' r, i.popDue s now = some (s', r) ∧ i.Inv s' ∧
    i.view s' = (popDue (i.view s) (i.ticks now)).1 ∧
    r.map (fun e => Timer.mk (i.index e.1) (i.ticks e.2)) = (popDue (i.view s) (i.ticks now)).2

end TimersSpec
