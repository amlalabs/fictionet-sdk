import Http3EngineSpec.Opening
import Http3EngineSpec.Receiving
import Http3EngineSpec.Sending
import Http3EngineSpec.ImplicitStreams

/-!
The concrete multiplexed stream-service boundary for HTTP/3.

RFC 9000 sections 2.1 and 4.6 separate cumulative stream names from live
storage. Each name space has a fixed live-row budget. `next` remembers every
implicitly opened identity; `retired` counts rows whose obligations have
ended. Compact intervals identify untouched implicit streams. An identity
below `next` absent from both the rows and those intervals is retired.
There is no list of tombstones. A peer's higher-numbered stream consumes
already admitted slots for implicit lower streams without materializing
their rows or producing a batch of application notifications.

Retirement is a service operation only after the stream's terminal notices,
send grants, and exposed receive/send leases have been returned. HTTP owns
additional QPACK or message obligations and must discharge those before asking
for retirement. Connection final-size charges survive physical retirement.

The schedule theorems establish live-row capacity, component storage bounds,
and exact connection accounting for these actual calls. This layer does not
yet identify a paired network byte trace or a rejected-early-data restart.
HTTP input admission and critical-stream output reservations are separate
engine responsibilities; an arbitrary call schedule is not a proof of their
protocol obligations.
-/

namespace Http3Stream
namespace Boundary

/-- A fixed-capacity table's mathematical view. Rows are stored in activation
order. Untouched ordinals use compact intervals, not full stream rows. -/
structure Space (α : Type) where
  capacity : Nat
  limit : Nat
  next : Nat := 0
  retired : Nat := 0
  implicit : List Implicit.Interval := []
  rows : List (Nat × α) := []
  deriving Repr

namespace Space

def initial (capacity : Nat) : Space α :=
  { capacity, limit := min capacity nameBound }

def Bounded (s : Space α) : Prop :=
  s.rows.length + Implicit.size s.implicit + s.retired = s.next ∧ s.next ≤ s.limit ∧
  s.limit ≤ s.retired + s.capacity ∧ s.limit ≤ nameBound

def names (s : Space α) : List Nat := s.rows.map Prod.fst ++ Implicit.expand s.implicit

def Names (s : Space α) : Prop :=
  s.names.Nodup ∧ (∀ n ∈ s.names, n < s.next) ∧ Implicit.Normal s.implicit

/-- Only an observed ordinal gets a row. A later implicit ordinal splits its
interval. A retired ordinal stays retired. The old range map allocated every
skipped row; numeric implicit opening does not require physical allocation
(RFC 9000 section 2.1). Higher ordinals use previously advertised credit. -/
def grow (s : Space α) (ordinal : Nat) (make : Nat → α) : Option (Space α) :=
  if ordinal < s.next then
    match Implicit.take ordinal s.implicit with
    | none => some s
    | some remaining => some { s with implicit := remaining, rows := s.rows ++ [(ordinal, make ordinal)] }
  else if s.limit ≤ ordinal then none
  else some { s with
    next := ordinal + 1
    implicit := s.implicit ++ Implicit.interval s.next (ordinal - s.next)
    rows := s.rows ++ [(ordinal, make ordinal)] }

/-- The caller has discharged the row's protocol and ownership obligations.
One retirement permits one further ordinal until the finite name space ends. -/
def retire (s : Space α) (index : Nat) : Option (Space α) :=
  if s.rows.length ≤ index then none
  else some { s with
    retired := s.retired + 1
    limit := min (s.limit + 1) nameBound
    rows := s.rows.eraseIdx index }

def update (s : Space α) (index : Nat) (value : α) : Space α :=
  { s with rows := s.rows.modify index (fun row => (row.1, value)) }

def lookup (s : Space α) (ordinal : Nat) : Option (Nat × α) :=
  s.rows.find? (fun row => row.1 == ordinal)

theorem initial_bounded (capacity : Nat) : (initial capacity : Space α).Bounded := by
  simp [initial, Bounded, Implicit.size]
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

theorem initial_names (capacity : Nat) : (initial capacity : Space α).Names := by
  simp [initial, Names, names, Implicit.expand, Implicit.Normal]

theorem live_bound {s : Space α} (h : s.Bounded) : s.rows.length ≤ s.capacity := by
  rcases h with ⟨count, opened, admitted, _⟩
  omega

theorem admitted_liability {s : Space α} (h : s.Bounded) :
    s.rows.length + Implicit.size s.implicit + (s.limit - s.next) ≤ s.capacity := by
  rcases h with ⟨count, opened, admitted, _⟩
  omega

/-- Physical rows and interval descriptors, plus every future ordinal the
peer may open, fit the already reserved storage. A long skipped interval
uses one descriptor, but its full stream-credit liability stays charged. -/
theorem sparse_storage {s : Space α} (bounded : s.Bounded) (named : s.Names) :
    s.rows.length + s.implicit.length + (s.limit - s.next) ≤ s.capacity := by
  have descriptors := Implicit.intervals_bound named.2.2
  have liability := admitted_liability bounded
  omega

theorem grow_bounded {s next : Space α} (h : s.Bounded) (ordinal : Nat) (make : Nat → α)
    (grown : s.grow ordinal make = some next) : next.Bounded := by
  unfold grow at grown
  split at grown
  · cases taken : Implicit.take ordinal s.implicit with
    | none => simp only [taken] at grown; cases grown; exact h
    | some remaining =>
      simp only [taken] at grown
      cases grown
      have count := Implicit.take_size taken
      rcases h with ⟨countBefore, opened, admitted, bound⟩
      simp only [Bounded, List.length_append, List.length_singleton]
      omega
  split at grown
  · cases grown
  cases grown
  rcases h with ⟨count, opened, admitted, bound⟩
  have added : Implicit.size (s.implicit ++ Implicit.interval s.next (ordinal - s.next)) =
      Implicit.size s.implicit + (ordinal - s.next) := by
    simp [Implicit.size_expand, Implicit.expand_append, Implicit.expand_interval]
  simp only [Bounded, List.length_append, List.length_singleton, added]
  omega

theorem grow_names {s next : Space α} (h : s.Names) (ordinal : Nat) (make : Nat → α)
    (grown : s.grow ordinal make = some next) : next.Names := by
  unfold grow at grown
  split at grown
  · cases taken : Implicit.take ordinal s.implicit with
    | none => simp only [taken] at grown; cases grown; exact h
    | some remaining =>
      simp only [taken] at grown
      cases grown
      obtain ⟨member, meaning⟩ := Implicit.take_meaning taken
      have perm := (List.Perm.refl (s.rows.map Prod.fst)).append (List.perm_cons_erase member)
      have reordered : (s.rows.map Prod.fst ++ ordinal :: Implicit.expand remaining).Perm s.names := by
        simpa only [names, meaning] using perm.symm
      refine ⟨?_, ?_, Implicit.take_normal h.2.2 taken⟩
      · simpa only [names, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append] using reordered.nodup_iff.mpr h.1
      · intro n member
        apply h.2.1 n
        apply reordered.mem_iff.mp
        simpa only [names, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append] using member
  split at grown
  · cases grown
  cases grown
  rename_i later admitted
  have range : (ordinal :: List.range' s.next (ordinal - s.next)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, List.nodup_range'⟩
    simp only [List.mem_range'_1]
    omega
  have combined : (s.names ++ ordinal :: List.range' s.next (ordinal - s.next)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨h.1, range, ?_⟩
    intro old oldMem new newMem eq
    have before := h.2.1 old oldMem
    have after : s.next ≤ new := by
      rcases List.mem_cons.mp newMem with same | inside
      · subst new; omega
      · exact (List.mem_range'_1.mp inside).1
    omega
  have reorder : (s.rows.map Prod.fst ++ ordinal ::
      (Implicit.expand s.implicit ++ List.range' s.next (ordinal - s.next))).Perm
      (s.names ++ ordinal :: List.range' s.next (ordinal - s.next)) := by
    simpa only [names, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      (List.Perm.refl (s.rows.map Prod.fst)).append
      ((List.perm_append_comm (l₁ := [ordinal]) (l₂ := Implicit.expand s.implicit)).append_right
        (List.range' s.next (ordinal - s.next)))
  have expanded : Implicit.expand (s.implicit ++ Implicit.interval s.next (ordinal - s.next)) =
      Implicit.expand s.implicit ++ List.range' s.next (ordinal - s.next) := by
    rw [Implicit.expand_append, Implicit.expand_interval]
  refine ⟨?_, ?_, Implicit.normal_append h.2.2 (Implicit.interval_normal _ _)⟩
  · simpa only [names, List.map_append, List.map_singleton, expanded, List.append_assoc,
      List.singleton_append] using reorder.nodup_iff.mpr combined
  · intro n member
    change n < ordinal + 1
    have member' : n ∈ s.names ++ ordinal :: List.range' s.next (ordinal - s.next) := by
      apply reorder.mem_iff.mp
      simpa only [names, List.map_append, List.map_singleton, expanded, List.append_assoc,
        List.singleton_append] using member
    rcases List.mem_append.mp member' with old | new
    · have := h.2.1 n old; omega
    · rcases List.mem_cons.mp new with same | inside
      · subst n; omega
      · have := (List.mem_range'_1.mp inside).2; omega

theorem retire_bounded {s next : Space α} (h : s.Bounded) (index : Nat)
    (retired : s.retire index = some next) : next.Bounded := by
  unfold retire at retired
  split at retired
  · cases retired
  rename_i valid
  cases retired
  rcases h with ⟨count, opened, admitted, bound⟩
  have indexBound : index < s.rows.length := by omega
  simp only [Bounded, List.length_eraseIdx_of_lt indexBound]
  omega

theorem retire_names {s next : Space α} (h : s.Names) (index : Nat)
    (retired : s.retire index = some next) : next.Names := by
  unfold retire at retired
  split at retired
  · cases retired
  cases retired
  have sub : ((s.rows.eraseIdx index).map Prod.fst ++ Implicit.expand s.implicit).Sublist s.names :=
    ((List.eraseIdx_sublist _ _).map Prod.fst).append (List.Sublist.refl _)
  exact ⟨h.1.sublist sub, fun n member => h.2.1 n (sub.subset member), h.2.2⟩

theorem update_bounded {s : Space α} (h : s.Bounded) (index : Nat) (value : α) :
    (s.update index value).Bounded := by
  simpa [update, Bounded] using h

private theorem modify_names (rows : List (Nat × α)) (index : Nat) (value : α) :
    (rows.modify index (fun row => (row.1, value))).map Prod.fst = rows.map Prod.fst := by
  induction rows generalizing index with
  | nil => simp
  | cons row rest ih =>
    cases index with
    | zero => rfl
    | succ index =>
      change row.1 :: (rest.modify index (fun row => (row.1, value))).map Prod.fst = _
      rw [ih]
      rfl

theorem update_names {s : Space α} (h : s.Names) (index : Nat) (value : α) :
    (s.update index value).Names := by
  have same : (s.update index value).rows.map Prod.fst = s.rows.map Prod.fst := modify_names _ _ _
  have sameNames : (s.update index value).names = s.names := by
    unfold names
    rw [same]
    rfl
  unfold Names
  rw [sameNames]
  exact h

private theorem modify_rows (rows : List (Nat × α)) (index : Nat) (value : α) (P : Nat → α → Prop)
    (before : ∀ row ∈ rows, P row.1 row.2)
    (changed : ∀ row, rows[index]? = some row → P row.1 value) :
    ∀ row ∈ rows.modify index (fun row => (row.1, value)), P row.1 row.2 := by
  induction rows generalizing index with
  | nil => simp
  | cons first rest ih =>
    cases index with
    | zero =>
      intro row member
      rcases List.mem_cons.mp member with eq | member
      · subst row
        exact changed first rfl
      · exact before row (List.mem_cons_of_mem _ member)
    | succ index =>
      intro row member
      rcases List.mem_cons.mp member with eq | member
      · subst row
        exact before first (by simp)
      · exact ih index (fun row h => before row (List.mem_cons_of_mem _ h))
          (fun row h => changed row h) row member

theorem update_rows {s : Space α} (index : Nat) (value : α) (P : Nat → α → Prop)
    (before : ∀ row ∈ s.rows, P row.1 row.2)
    (changed : ∀ row, s.rows[index]? = some row → P row.1 value) :
    ∀ row ∈ (s.update index value).rows, P row.1 row.2 :=
  modify_rows s.rows index value P before changed

theorem grow_rows {s next : Space α} {ordinal : Nat} {make : Nat → α}
    (grown : s.grow ordinal make = some next) (P : Nat → α → Prop)
    (before : ∀ row ∈ s.rows, P row.1 row.2)
    (fresh : ∀ n, n ≤ ordinal → P n (make n)) :
    ∀ row ∈ next.rows, P row.1 row.2 := by
  unfold grow at grown
  split at grown
  · cases taken : Implicit.take ordinal s.implicit with
    | none => simp only [taken] at grown; cases grown; exact before
    | some remaining =>
      simp only [taken] at grown
      cases grown
      intro row member
      rcases List.mem_append.mp member with old | new
      · exact before row old
      · have same := List.mem_singleton.mp new
        subst row
        exact fresh ordinal (Nat.le_refl _)
  split at grown
  · cases grown
  cases grown
  intro row member
  rcases List.mem_append.mp member with old | new
  · exact before row old
  · have same := List.mem_singleton.mp new
    subst row
    exact fresh ordinal (Nat.le_refl _)

theorem retire_rows {s next : Space α} {index : Nat}
    (retired : s.retire index = some next) (P : Nat → α → Prop)
    (before : ∀ row ∈ s.rows, P row.1 row.2) :
    ∀ row ∈ next.rows, P row.1 row.2 := by
  unfold retire at retired
  split at retired
  · cases retired
  cases retired
  intro row member
  exact before row ((List.eraseIdx_sublist _ _).subset member)

def weight (s : Space α) (f : α → Nat) : Nat := (s.rows.map (fun row => f row.2)).sum

private theorem modify_weight (rows : List (Nat × α)) (index : Nat) (value : α)
    (f : α → Nat) (old : Nat × α) (found : rows[index]? = some old) :
    ((rows.modify index (fun row => (row.1, value))).map (fun row => f row.2)).sum + f old.2 =
      (rows.map (fun row => f row.2)).sum + f value := by
  induction rows generalizing index with
  | nil => cases found
  | cons first rest ih =>
    cases index with
    | zero =>
      cases found
      simp only [List.modify, List.modifyTailIdx_zero, List.modifyHead_cons, List.map_cons, List.sum_cons]
      omega
    | succ index =>
      have next := ih index found
      change f first.2 + ((rest.modify index (fun row => (row.1, value))).map (fun row => f row.2)).sum + f old.2 =
        f first.2 + (rest.map (fun row => f row.2)).sum + f value
      omega

theorem update_weight {s : Space α} (index : Nat) (value : α) (f : α → Nat)
    (old : Nat × α) (found : s.rows[index]? = some old) :
    (s.update index value).weight f + f old.2 = s.weight f + f value :=
  modify_weight s.rows index value f old found

theorem member_weight {s : Space α} (f : α → Nat) (row : Nat × α)
    (member : row ∈ s.rows) : f row.2 ≤ s.weight f := by
  change f row.2 ≤ (s.rows.map (fun pair => f pair.2)).sum
  have mapped := List.mem_map_of_mem (f := fun pair : Nat × α => f pair.2) member
  have single : ∀ (values : List Nat) (value : Nat), value ∈ values → value ≤ values.sum := by
    intro values value contains
    induction values with
    | nil => cases contains
    | cons first rest ih =>
      simp only [List.mem_cons] at contains
      simp only [List.sum_cons]
      rcases contains with equal | inside
      · omega
      · have := ih inside
        omega
  exact single _ _ mapped

private theorem erase_weight (rows : List (Nat × α)) (index : Nat)
    (f : α → Nat) (old : Nat × α) (found : rows[index]? = some old) :
    ((rows.eraseIdx index).map (fun row => f row.2)).sum + f old.2 =
      (rows.map (fun row => f row.2)).sum := by
  induction rows generalizing index with
  | nil => cases found
  | cons first rest ih =>
    cases index with
    | zero =>
      cases found
      simp only [List.eraseIdx_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ index =>
      have next := ih index found
      simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem retire_weight {s next : Space α} (index : Nat) (f : α → Nat)
    (old : Nat × α) (found : s.rows[index]? = some old)
    (retired : s.retire index = some next) : next.weight f + f old.2 = s.weight f := by
  unfold retire at retired
  split at retired
  · cases retired
  cases retired
  exact erase_weight s.rows index f old found

theorem grow_weight_zero {s next : Space α} (ordinal : Nat) (make : Nat → α) (f : α → Nat)
    (zero : ∀ n, f (make n) = 0) (grown : s.grow ordinal make = some next) :
    next.weight f = s.weight f := by
  unfold grow at grown
  split at grown
  · cases taken : Implicit.take ordinal s.implicit <;> simp only [taken] at grown <;> cases grown
    · rfl
    · simp [weight, List.map_append, zero]
  split at grown
  · cases grown
  cases grown
  simp [weight, List.map_append, zero]

theorem grow_capacity {s next : Space α} {ordinal : Nat} {make : Nat → α}
    (grown : s.grow ordinal make = some next) : next.capacity = s.capacity := by
  unfold grow at grown
  split at grown
  · cases taken : Implicit.take ordinal s.implicit <;> simp only [taken] at grown <;> cases grown <;> rfl
  split at grown
  · cases grown
  cases grown
  rfl

/-- Every untouched ordinal below the high-water mark can still activate.
Skipping an ordinal cannot silently retire it or refuse its later data. -/
theorem activate_implicit {s : Space α} (named : s.Names) {ordinal : Nat}
    (member : ordinal ∈ Implicit.expand s.implicit) (make : Nat → α) :
    ∃ next, s.grow ordinal make = some next ∧
      next.rows = s.rows ++ [(ordinal, make ordinal)] := by
  have earlier := named.2.1 ordinal (List.mem_append_right _ member)
  have available := Implicit.take_complete member
  cases taken : Implicit.take ordinal s.implicit with
  | none => simp [taken] at available
  | some remaining =>
    exact ⟨{ s with implicit := remaining, rows := s.rows ++ [(ordinal, make ordinal)] },
      by simp [grow, earlier, taken], rfl⟩

/-- Once an identity has been activated, or has retired, a repeated provider
observation cannot allocate it again. The complement of the implicit intervals
supplies this summary without retaining a lifetime tombstone collection. -/
theorem no_reactivation {s : Space α} {ordinal : Nat} (earlier : ordinal < s.next)
    (absent : ordinal ∉ Implicit.expand s.implicit) (make : Nat → α) :
    s.grow ordinal make = some s := by
  have empty : Implicit.take ordinal s.implicit = none := by
    cases taken : Implicit.take ordinal s.implicit with
    | none => rfl
    | some remaining => exact False.elim (absent (Implicit.take_meaning taken).1)
  simp [grow, earlier, empty]

theorem retire_capacity {s next : Space α} {index : Nat}
    (retired : s.retire index = some next) : next.capacity = s.capacity := by
  unfold retire at retired
  split at retired
  · cases retired
  cases retired
  rfl

end Space

namespace SparseExamples

def high : Space Nat := ((Space.initial 1000000).grow 999999 id).getD (Space.initial 1000000)
def lower : Space Nat := (high.grow 4 id).getD high
def retired : Space Nat := (lower.retire 0).getD lower

example : high.rows = [(999999, 999999)] ∧ high.implicit = [(0, 999999)] ∧
    high.next = 1000000 := by decide

example : lower.rows = [(999999, 999999), (4, 4)] ∧
    lower.implicit = [(0, 4), (5, 999994)] := by decide

example : retired.rows = [(4, 4)] ∧ retired.retired = 1 ∧
    retired.grow 999999 id = some retired := ⟨rfl, rfl, rfl⟩

example : (Space.initial 4 : Space Nat).grow 4 id = none := rfl

example : high.Bounded :=
  Space.grow_bounded (Space.initial_bounded 1000000) 999999 id rfl

example : high.Names :=
  Space.grow_names (Space.initial_names 1000000) 999999 id rfl

example : lower.Bounded := Space.grow_bounded
  (Space.grow_bounded (next := high) (Space.initial_bounded 1000000) 999999 id rfl) 4 id rfl

end SparseExamples

inductive EndCause where
  | finished
  | reset (code : Nat)
  deriving DecidableEq, Repr

structure StreamEnd where
  finalSize : Nat
  cause : EndCause
  deriving DecidableEq, Repr

/-- Every byte still present is below the cumulative charge. This fact
also proves that a legal receive stream never reaches the delivery overflow
guard merely because its parser reads a partial chunk. -/
def Received (s : Receiving) : Prop :=
  s.buffer.base ≤ s.credit.used ∧
  ∀ offset byte, s.buffer.get offset = some byte → offset < s.credit.used

theorem received_initial (key : Key) (window : Nat) : Received (Receiving.initial key window) := by
  refine ⟨Nat.zero_le _, ?_⟩
  intro offset byte held
  change (ByteStream.ReceiveBuffer.empty _ _).get offset = some byte at held
  rw [ByteStream.ReceiveBuffer.get_empty] at held
  cases held

theorem received_frontier {s : Receiving} (h : Received s) : s.buffer.frontier ≤ s.credit.used := by
  by_cases bounded : s.buffer.frontier ≤ s.credit.used
  · exact bounded
  · have before : s.credit.used < s.buffer.frontier := by omega
    obtain ⟨byte, held⟩ := s.buffer.get_below_frontier s.credit.used h.1 before
    have := h.2 _ _ held
    omega

theorem received_receive {s : Receiving} (h : Received s) (segment : ByteStream.OffsetData UInt8) :
    Received (s.receive segment).2 := by
  unfold Receiving.receive
  split <;> try exact h
  split <;> try exact h
  constructor
  · rw [ByteStream.ReceiveBuffer.base_store]
    dsimp [ByteStream.Credit.chargeTo]
    have := h.1
    omega
  · intro offset byte held
    rw [ByteStream.ReceiveBuffer.get_store] at held
    cases old : s.buffer.get offset with
    | some previous =>
      have := h.2 _ _ old
      dsimp [ByteStream.Credit.chargeTo]
      omega
    | none =>
      simp only [old] at held
      split at held
      · have bounds := ByteStream.OffsetData.get_some held
        dsimp [ByteStream.Credit.chargeTo]
        omega
      · cases held

theorem received_deliver {s : Receiving} (h : Received s) : Received s.deliver.2 := by
  unfold Receiving.deliver
  split <;> try exact h
  split <;> try exact h
  rename_i token maximum waiting
  dsimp only
  split <;> try exact h
  split <;> try exact h
  constructor
  · rw [ByteStream.ReceiveBuffer.base_take]
    have frontier := received_frontier h
    have length := Nat.min_le_right maximum s.buffer.readableLength
    dsimp only
    unfold ByteStream.ReceiveBuffer.frontier at frontier
    omega
  · intro offset byte held
    rw [ByteStream.ReceiveBuffer.get_take] at held
    split at held
    · cases held
    · exact h.2 _ _ held

theorem received_call {s : Receiving} (h : Received s) (action : Receiving.Action) :
    Received (Receiving.call s action).2 := by
  cases action with
  | receive segment => exact received_receive h segment
  | deliver => exact received_deliver h
  | read maximum =>
    simp only [Receiving.call, Receiving.read]
    split <;> try exact h
    split <;> try exact h
    split <;> try exact h
    split <;> exact h
  | pull =>
    simp only [Receiving.call, Receiving.pull]
    split <;> exact h
  | release token =>
    simp only [Receiving.call, Receiving.release]
    split <;> try exact h
    split <;> try exact h
    split <;> exact h
  | cancelRead =>
    simp only [Receiving.call, Receiving.cancelRead]
    split <;> exact h
  | close =>
    simp only [Receiving.call, Receiving.close, Receiving.cancelRead]
    split <;> exact h
  | restart =>
    simp only [Receiving.call, Receiving.restart]
    split <;> try exact h
    split <;> try exact h
    refine ⟨Nat.zero_le _, ?_⟩
    intro offset byte held
    change (ByteStream.ReceiveBuffer.empty _ _).get offset = some byte at held
    rw [ByteStream.ReceiveBuffer.get_empty] at held
    cases held

theorem delivery_offset_fits {s : Receiving} (bounded : s.Bounded) (received : Received s) (maximum : Nat) :
    (s.buffer.take maximum).2.base < streamBound := by
  rw [ByteStream.ReceiveBuffer.base_take]
  have front := received_frontier received
  have count := Nat.min_le_right maximum s.buffer.readableLength
  have limit := bounded.2.2.2.1
  unfold ByteStream.ReceiveBuffer.frontier at front
  omega

/-- FIN and RESET_STREAM charge even missing bytes, without inventing data
or advancing the buffer. RFC 9000 section 4.5 requires this independently of
whether the application has received or released any bytes. -/
def chargeFinal (s : Receiving) (finalSize : Nat) : Option Receiving :=
  if finalSize < s.credit.used ∨ s.credit.limit < finalSize then none
  else some { s with credit := s.credit.chargeTo finalSize }

theorem chargeFinal_bounded {s next : Receiving} (h : s.Bounded) (finalSize : Nat)
    (charged : chargeFinal s finalSize = some next) : next.Bounded := by
  unfold chargeFinal at charged
  split at charged
  · cases charged
  cases charged
  rcases h with ⟨capacity, window, base, used, nonneg, limit, backed, returned, serial, slot, owned⟩
  refine ⟨capacity, window, base, ?_, nonneg, limit, backed, returned, serial, slot, owned⟩
  dsimp [ByteStream.Credit.chargeTo]
  omega

theorem chargeFinal_received {s next : Receiving} (h : Received s) (finalSize : Nat)
    (charged : chargeFinal s finalSize = some next) : Received next := by
  unfold chargeFinal at charged
  split at charged
  · cases charged
  cases charged
  constructor
  · dsimp [ByteStream.Credit.chargeTo]
    have := h.1
    omega
  · intro offset byte held
    have := h.2 offset byte held
    dsimp [ByteStream.Credit.chargeTo]
    omega

theorem chargeFinal_exact {s next : Receiving} (finalSize : Nat)
    (charged : chargeFinal s finalSize = some next) :
    next.credit.used = finalSize ∧ next.buffer = s.buffer ∧ next.slot = s.slot := by
  unfold chargeFinal at charged
  split at charged
  · cases charged
  cases charged
  simp only [ByteStream.Credit.chargeTo]
  exact ⟨by omega, trivial, trivial⟩

theorem charge_bounded {s : Receiving} (h : s.Bounded) (stop : Nat)
    (allowed : (stop : Int) ≤ s.credit.limit) :
    ({ s with credit := s.credit.chargeTo stop } : Receiving).Bounded := by
  rcases h with ⟨capacity, window, base, used, nonneg, limit, backed, returned, serial, slot, owned⟩
  refine ⟨capacity, window, base, ?_, nonneg, limit, backed, returned, serial, slot, owned⟩
  dsimp [ByteStream.Credit.chargeTo]
  omega

theorem charge_received {s : Receiving} (h : Received s) (stop : Nat) :
    Received { s with credit := s.credit.chargeTo stop } := by
  constructor
  · have := h.1
    dsimp [ByteStream.Credit.chargeTo]
    omega
  · intro offset byte held
    have := h.2 offset byte held
    dsimp [ByteStream.Credit.chargeTo]
    omega

/-- A stream row owns its notice slots. A blocked send reservation occupies
only this row, so it cannot sit at the head of a shared input queue and hold
up a close, a release, or another stream's critical traffic. -/
structure Row where
  receive : Receiving
  send : Sending
  announced : Bool := false
  active : Bool := false
  publishedReceive : Nat := 0
  pendingReserve : Option Nat := none
  receiveEnd : Option StreamEnd := none
  receiveEndTaken : Bool := false
  receiveStopped : Bool := false
  sendEnded : Bool := false
  wireEnd : Option EndCause := none
  wireStop : Option Nat := none
  stopped : Option Nat := none
  stoppedTaken : Bool := false
  deriving Repr

namespace Row

def initial (key : Key) (receiveWindow sendWindow sendLimit : Nat) : Row :=
  { receive := .initial key receiveWindow, send := .initial key sendWindow sendLimit,
    publishedReceive := min receiveWindow (streamBound - 1) }

def Bounded (s : Row) : Prop :=
  s.receive.Bounded ∧ Received s.receive ∧ s.send.Bounded ∧
  s.receive.key = s.send.key ∧
  (∀ amount, s.pendingReserve = some amount → 0 < amount ∧ amount ≤ s.send.capacity) ∧
  (∀ ending, s.receiveEnd = some ending → ending.finalSize = s.receive.credit.used ∧
    match ending.cause with | .finished => True | .reset code => code < streamBound) ∧
  (∀ code, s.stopped = some code → code < streamBound)

def finalReady (s : Row) : Bool :=
  match s.receiveEnd with
  | none => false
  | some ending =>
    match ending.cause with
    | .reset _ => true
    | .finished =>
      (s.receiveStopped || decide (s.receive.buffer.base = ending.finalSize)) &&
        match s.receive.slot with | .leased _ _ _ true => false | _ => true

/-- A FIN notice follows all data notices, but does not await release of
their leases. Waiting for release here would deadlock consumers that retain
the last chunk until they see EOF. A reset has no such delivery obligation. -/
def pullEnd (s : Row) : Option StreamEnd × Row :=
  if s.announced && !s.receiveEndTaken && s.finalReady then
    (s.receiveEnd, { s with receive := s.receive.cancelRead.2, receiveEndTaken := true })
  else (none, s)

def keepEnd (s : Row) : Bool :=
  s.receiveEndTaken || match s.receiveEnd with | some ⟨_, .reset _⟩ => true | _ => false

/-- Final size is immutable. A later reset may replace a FIN's cause until
the terminal notice is taken, but may not replace its size. -/
def endReceive (s : Row) (ending : StreamEnd) : Option Row :=
  if (match ending.cause with | .finished => false | .reset code => decide (streamBound ≤ code)) then none
  else if (match s.receiveEnd with | none => false | some old => decide (old.finalSize ≠ ending.finalSize)) then none
  else match chargeFinal s.receive ending.finalSize with
    | none => none
    | some charged =>
      let receive := match ending.cause with | .finished => charged | .reset _ => charged.close
      let receiveEnd := if s.keepEnd then s.receiveEnd else some ending
      some { s with receive, receiveEnd }

/-- Retirement never steals a lease or a notice. Buffered bytes remaining
after reset are private and can be discarded when this predicate permits
retirement. The provider transfers their final-size charge to its retired
counter and renews only the corresponding connection credit. -/
def retirable (s : Row) : Bool :=
  s.announced && s.receiveEndTaken && s.sendEnded && s.pendingReserve.isNone &&
    s.wireEnd.isNone && s.wireStop.isNone &&
    (s.stopped.isNone || s.stoppedTaken) &&
    (match s.receive.slot with | .idle => true | _ => false) &&
    (match s.send.slot with | .idle => true | _ => false)

def cleaned (s : Row) : Bool :=
  s.receive.closed && s.send.closed && s.pendingReserve.isNone &&
    s.wireEnd.isNone && s.wireStop.isNone &&
    (match s.receive.slot with | .idle => true | _ => false) &&
    (match s.send.slot with | .idle => true | _ => false)

theorem initial_bounded (key : Key) (receiveWindow sendWindow sendLimit : Nat) :
    (initial key receiveWindow sendWindow sendLimit).Bounded := by
  refine ⟨Receiving.initial_bounded _ _, received_initial _ _, Sending.initial_bounded _ _ _, rfl, ?_, ?_, ?_⟩
  all_goals intro value impossible; cases impossible

theorem pullEnd_bounded {s : Row} (h : s.Bounded) : s.pullEnd.2.Bounded := by
  unfold pullEnd
  split
  · have bounded := Receiving.cancelRead_bounded h.1
    have received := received_call h.2.1 Receiving.Action.cancelRead
    refine ⟨bounded, received, h.2.2.1, ?_, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2⟩
    · simp only [Receiving.cancelRead]
      split <;> exact h.2.2.2.1
    · intro ending stored
      simp only [Receiving.cancelRead]
      split <;> exact h.2.2.2.2.2.1 ending stored
  · exact h

theorem pullEnd_counts (s : Row) :
    s.pullEnd.2.receive.credit.used = s.receive.credit.used ∧
    s.pullEnd.2.receive.released = s.receive.released ∧ s.pullEnd.2.send = s.send := by
  unfold pullEnd
  split
  · simp only [Receiving.cancelRead]
    split <;> simp
  · exact ⟨rfl, rfl, rfl⟩

theorem endReceive_bounded {s next : Row} (h : s.Bounded) (ending : StreamEnd)
    (ended : s.endReceive ending = some next) : next.Bounded := by
  unfold endReceive at ended
  by_cases invalidCode : (match ending.cause with | .finished => false | .reset code => decide (streamBound ≤ code)) = true
  · simp only [ite_eq_left invalidCode] at ended
    cases ended
  simp only [ite_eq_right invalidCode] at ended
  by_cases wrongSize : (match s.receiveEnd with | none => false | some old => decide (old.finalSize ≠ ending.finalSize)) = true
  · simp only [ite_eq_left wrongSize] at ended
    cases ended
  simp only [ite_eq_right wrongSize] at ended
  cases charge : chargeFinal s.receive ending.finalSize with
  | none => simp only [charge] at ended; cases ended
  | some charged =>
    simp only [charge] at ended
    have codeValid := invalidCode
    have sizeSame := wrongSize
    clear invalidCode wrongSize
    cases ended
    have bounded := chargeFinal_bounded h.1 ending.finalSize charge
    have received := chargeFinal_received h.2.1 ending.finalSize charge
    have exactSize := chargeFinal_exact ending.finalSize charge
    have sameKey : charged.key = s.receive.key := by
      unfold chargeFinal at charge
      split at charge
      · cases charge
      cases charge
      rfl
    cases cause : ending.cause with
    | finished =>
      simp only
      refine ⟨bounded, received, h.2.2.1, sameKey.trans h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2⟩
      intro final stored
      split at stored
      · have old := h.2.2.2.2.2.1 final stored
        have stored' : s.receiveEnd = some final := stored
        have eqSize : final.finalSize = ending.finalSize := by simpa [stored'] using sizeSame
        exact ⟨eqSize.trans exactSize.1.symm, old.2⟩
      · cases stored
        exact ⟨exactSize.1.symm, by simp [cause]⟩
    | reset code =>
      simp only
      have closedReceived := received_call received Receiving.Action.close
      have closedBounded := Receiving.close_bounded bounded
      have closedKey : charged.close.key = charged.key := by
        simp only [Receiving.close, Receiving.cancelRead]
        split <;> rfl
      have closedUsed : charged.close.credit.used = charged.credit.used := by
        simp only [Receiving.close, Receiving.cancelRead]
        split <;> rfl
      refine ⟨closedBounded, closedReceived, h.2.2.1, closedKey.trans (sameKey.trans h.2.2.2.1), h.2.2.2.2.1, ?_, h.2.2.2.2.2.2⟩
      intro final stored
      rw [closedUsed]
      split at stored
      · have old := h.2.2.2.2.2.1 final stored
        have stored' : s.receiveEnd = some final := stored
        have eqSize : final.finalSize = ending.finalSize := by simpa [stored'] using sizeSame
        exact ⟨eqSize.trans exactSize.1.symm, old.2⟩
      · cases stored
        exact ⟨exactSize.1.symm, by simpa [cause] using codeValid⟩

theorem endReceive_counts {s next : Row} (ending : StreamEnd)
    (ended : s.endReceive ending = some next) :
    s.receive.credit.used ≤ ending.finalSize ∧ next.receive.credit.used = ending.finalSize ∧
    next.receive.released = s.receive.released ∧ next.send = s.send := by
  unfold endReceive at ended
  by_cases invalidCode : (match ending.cause with | .finished => false | .reset code => decide (streamBound ≤ code)) = true
  · simp only [ite_eq_left invalidCode] at ended
    cases ended
  simp only [ite_eq_right invalidCode] at ended
  by_cases wrongSize : (match s.receiveEnd with | none => false | some old => decide (old.finalSize ≠ ending.finalSize)) = true
  · simp only [ite_eq_left wrongSize] at ended
    cases ended
  simp only [ite_eq_right wrongSize] at ended
  cases charge : chargeFinal s.receive ending.finalSize with
  | none => simp only [charge] at ended; cases ended
  | some charged =>
    simp only [charge] at ended
    cases ended
    unfold chargeFinal at charge
    split at charge
    · cases charge
    cases charge
    cases ending.cause
    · exact ⟨by omega, by simp only [ByteStream.Credit.chargeTo]; omega, rfl, rfl⟩
    · simp only [Receiving.close, Receiving.cancelRead]
      split <;> simp [ByteStream.Credit.chargeTo] <;> omega

end Row

/-- The connection account keeps cumulative wire charges after rows retire.
`consumed` includes released data and explicitly discarded reset remainder;
delivery alone does not renew credit. -/
structure ReceiveAccount where
  capacity : Nat
  credit : ByteStream.Credit
  consumed : Nat := 0
  deriving DecidableEq, Repr

namespace ReceiveAccount

def initial (capacity : Nat) : ReceiveAccount :=
  let capacity := min capacity (streamBound - 1)
  { capacity, credit := ⟨capacity, 0⟩ }

def Bounded (s : ReceiveAccount) : Prop :=
  s.capacity < streamBound ∧ 0 ≤ s.credit.limit ∧ s.credit.limit < streamBound ∧
  s.credit.used ≤ s.credit.limit ∧ s.consumed ≤ s.credit.used ∧
  s.credit.limit ≤ s.capacity + s.consumed

def charge (s : ReceiveAccount) (old stop : Nat) : Option ReceiveAccount :=
  let amount := stop - old
  if s.credit.limit < s.credit.used + amount then none
  else some { s with credit := s.credit.charge amount }

/-- The caller identifies which already charged stream bytes are returned.
The per-stream ownership transition, not this counter, proves uniqueness. -/
def consume (s : ReceiveAccount) (amount : Nat) : Option ReceiveAccount :=
  if s.credit.used < s.consumed + amount then none
  else
    let consumed := s.consumed + amount
    some { s with
      consumed := consumed
      credit := s.credit.raise (min (s.capacity + consumed) (streamBound - 1)) }

theorem initial_bounded (capacity : Nat) : (initial capacity).Bounded := by
  simp only [initial, Bounded]
  have positive : 0 < streamBound := by decide
  have bounded := Nat.min_le_right capacity (streamBound - 1)
  omega

theorem charge_bounded {s next : ReceiveAccount} (h : s.Bounded) (old stop : Nat)
    (charged : s.charge old stop = some next) : next.Bounded := by
  unfold charge at charged
  dsimp only at charged
  split at charged
  · cases charged
  cases charged
  rcases h with ⟨capacity, nonneg, limit, used, consumed, backed⟩
  refine ⟨capacity, nonneg, limit, ?_, ?_, backed⟩ <;>
    dsimp [ByteStream.Credit.charge] <;> omega

theorem consume_bounded {s next : ReceiveAccount} (h : s.Bounded) (amount : Nat)
    (consumed : s.consume amount = some next) : next.Bounded := by
  unfold consume at consumed
  split at consumed
  · cases consumed
  cases consumed
  rcases h with ⟨capacity, nonneg, limit, used, returned, backed⟩
  simp only [Bounded, ByteStream.Credit.raise]
  have positive : 0 < streamBound := by decide
  omega

theorem charge_exact {s next : ReceiveAccount} (old stop : Nat)
    (charged : s.charge old stop = some next) :
    next.credit.used = s.credit.used + (stop - old) ∧
    next.credit.limit = s.credit.limit ∧ next.consumed = s.consumed := by
  unfold charge at charged
  dsimp only at charged
  split at charged
  · cases charged
  cases charged
  exact ⟨rfl, rfl, rfl⟩

theorem consume_exact {s next : ReceiveAccount} (amount : Nat)
    (consumed : s.consume amount = some next) :
    next.credit.used = s.credit.used ∧ next.consumed = s.consumed + amount := by
  unfold consume at consumed
  split at consumed
  · cases consumed
  cases consumed
  exact ⟨rfl, rfl⟩

end ReceiveAccount

namespace Row

inductive ReceiveOperation where
  | read (maximum : Nat)
  | deliver
  | pull
  | release (token : Token)
  | cancelRead
  deriving DecidableEq, Repr

def ReceiveOperation.action : ReceiveOperation → Receiving.Action
  | .read maximum => .read maximum
  | .deliver => .deliver
  | .pull => .pull
  | .release token => .release token
  | .cancelRead => .cancelRead

def ReceiveOperation.needsLive : ReceiveOperation → Bool
  | .read _ | .deliver => true
  | _ => false

theorem receiveOperation_fixed (s : Receiving) (operation : ReceiveOperation) :
    (Receiving.call s operation.action).2.key = s.key ∧
    (Receiving.call s operation.action).2.credit.used = s.credit.used := by
  cases operation with
  | read maximum =>
    simp only [ReceiveOperation.action, Receiving.call, Receiving.read]
    split <;> try exact ⟨rfl, rfl⟩
    split <;> try exact ⟨rfl, rfl⟩
    split <;> try exact ⟨rfl, rfl⟩
    split <;> exact ⟨rfl, rfl⟩
  | deliver =>
    simp only [ReceiveOperation.action, Receiving.call, Receiving.deliver]
    split <;> try exact ⟨rfl, rfl⟩
    split <;> try exact ⟨rfl, rfl⟩
    split <;> try exact ⟨rfl, rfl⟩
    split <;> exact ⟨rfl, rfl⟩
  | pull =>
    simp only [ReceiveOperation.action, Receiving.call, Receiving.pull]
    split <;> exact ⟨rfl, rfl⟩
  | release token =>
    simp only [ReceiveOperation.action, Receiving.call, Receiving.release]
    split <;> try exact ⟨rfl, rfl⟩
    split <;> try exact ⟨rfl, rfl⟩
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  | cancelRead =>
    simp only [ReceiveOperation.action, Receiving.call, Receiving.cancelRead]
    split <;> exact ⟨rfl, rfl⟩

def receiveCall (s : Row) (operation : ReceiveOperation) : Receiving.Observation × Row :=
  let result := Receiving.call s.receive operation.action
  (result.1, { s with receive := result.2 })

theorem receiveCall_bounded {s : Row} (h : s.Bounded) (operation : ReceiveOperation) :
    (s.receiveCall operation).2.Bounded := by
  have fixed := receiveOperation_fixed s.receive operation
  refine ⟨Receiving.call_bounded h.1 _, received_call h.2.1 _, h.2.2.1,
    fixed.1.trans h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2⟩
  intro ending ended
  have known := h.2.2.2.2.2.1 ending ended
  exact ⟨known.1.trans fixed.2.symm, known.2⟩

theorem receiveCall_used (s : Row) (operation : ReceiveOperation) :
    (s.receiveCall operation).2.receive.credit.used = s.receive.credit.used :=
  (receiveOperation_fixed s.receive operation).2

theorem receiveCall_released (s : Row) (operation : ReceiveOperation) :
    s.receive.released ≤ (s.receiveCall operation).2.receive.released := by
  cases operation with
  | read maximum =>
    simp only [receiveCall, ReceiveOperation.action, Receiving.call, Receiving.read]
    split <;> try exact Nat.le_refl _
    split <;> try exact Nat.le_refl _
    split <;> try exact Nat.le_refl _
    split <;> exact Nat.le_refl _
  | deliver =>
    simp only [receiveCall, ReceiveOperation.action, Receiving.call, Receiving.deliver]
    split <;> try exact Nat.le_refl _
    split <;> try exact Nat.le_refl _
    split <;> try exact Nat.le_refl _
    split <;> exact Nat.le_refl _
  | pull =>
    simp only [receiveCall, ReceiveOperation.action, Receiving.call, Receiving.pull]
    split <;> exact Nat.le_refl _
  | release token =>
    simp only [receiveCall, ReceiveOperation.action, Receiving.call, Receiving.release]
    split <;> try exact Nat.le_refl _
    split <;> try exact Nat.le_refl _
    dsimp only
    split <;> omega
  | cancelRead =>
    simp only [receiveCall, ReceiveOperation.action, Receiving.call, Receiving.cancelRead]
    split <;> exact Nat.le_refl _

/-- Once a final size is known, data cannot extend it. Closed reset streams
ignore retransmitted bytes after this final-size check, retaining the charge
already made for the whole stream. -/
def store (s : Row) (segment : ByteStream.OffsetData UInt8) : Option Row :=
  if (match s.receiveEnd with | none => false | some ending => decide (ending.finalSize < segment.stop)) then none
  else if s.receive.credit.limit < segment.stop then none
  else
    let received := (s.receive.receive segment).2
    some { s with receive := { received with credit := received.credit.chargeTo segment.stop } }

def beyondFinal (s : Row) (stop : Nat) : Bool :=
  match s.receiveEnd with | some ending => decide (ending.finalSize < stop) | none => false

theorem store_bounded {s next : Row} (h : s.Bounded) (segment : ByteStream.OffsetData UInt8)
    (stored : s.store segment = some next) : next.Bounded := by
  unfold store at stored
  by_cases beyond : (match s.receiveEnd with | none => false | some ending => decide (ending.finalSize < segment.stop)) = true
  · simp only [ite_eq_left beyond] at stored
    cases stored
  simp only [ite_eq_right beyond] at stored
  split at stored
  · cases stored
  cases stored
  have limitSame : (s.receive.receive segment).2.credit.limit = s.receive.credit.limit := by
    unfold Receiving.receive
    split <;> rfl
  have fixed : (s.receive.receive segment).2.key = s.receive.key := by
    unfold Receiving.receive
    split <;> try rfl
  refine ⟨charge_bounded (Receiving.receive_bounded h.1 _) segment.stop (by rw [limitSame]; omega),
    charge_received (received_receive h.2.1 _) _, h.2.2.1,
    fixed.trans h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2⟩
  intro ending ended
  have ended' : s.receiveEnd = some ending := ended
  have known := h.2.2.2.2.2.1 ending ended'
  have stopBound : segment.stop ≤ ending.finalSize := by simpa [ended'] using beyond
  refine ⟨?_, known.2⟩
  unfold Receiving.receive
  split <;> dsimp [ByteStream.Credit.chargeTo] <;> omega

theorem store_counts {s next : Row} (segment : ByteStream.OffsetData UInt8)
    (stored : s.store segment = some next) :
    next.receive.credit.used = max s.receive.credit.used segment.stop ∧
    next.receive.released = s.receive.released ∧ next.send = s.send := by
  unfold store at stored
  by_cases beyond : (match s.receiveEnd with | none => false | some ending => decide (ending.finalSize < segment.stop)) = true
  · simp only [ite_eq_left beyond] at stored
    cases stored
  simp only [ite_eq_right beyond] at stored
  split at stored
  · cases stored
  cases stored
  unfold Receiving.receive
  split <;> simp [ByteStream.Credit.chargeTo, Nat.max_assoc]

theorem replaceReceive_bounded {s : Row} (h : s.Bounded) (receive : Receiving)
    (bounded : receive.Bounded) (received : Received receive)
    (key : receive.key = s.receive.key) (used : receive.credit.used = s.receive.credit.used) :
    ({ s with receive } : Row).Bounded := by
  refine ⟨bounded, received, h.2.2.1, key.trans h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2⟩
  intro ending ended
  rw [used]
  exact h.2.2.2.2.2.1 ending ended

theorem replaceSend_bounded {s : Row} (h : s.Bounded) (send : Sending)
    (bounded : send.Bounded) (key : send.key = s.send.key) (capacity : send.capacity = s.send.capacity) :
    ({ s with send } : Row).Bounded := by
  refine ⟨h.1, h.2.1, bounded, h.2.2.2.1.trans key.symm, ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  intro amount pending
  rw [capacity]
  exact h.2.2.2.2.1 amount pending

theorem cancelReceive_bounded {s : Row} (h : s.Bounded) :
    ({ s with receive := s.receive.cancelRead.2 } : Row).Bounded := by
  apply replaceReceive_bounded h _ (Receiving.cancelRead_bounded h.1)
    (received_call h.2.1 .cancelRead)
  all_goals simp only [Receiving.cancelRead]; split <;> rfl

theorem closeReceive_bounded {s : Row} (h : s.Bounded) :
    ({ s with receive := s.receive.close } : Row).Bounded := by
  apply replaceReceive_bounded h _ (Receiving.close_bounded h.1)
    (received_call h.2.1 .close)
  all_goals simp only [Receiving.close, Receiving.cancelRead]; split <;> rfl

theorem clearPending_bounded {s : Row} (h : s.Bounded) :
    ({ s with pendingReserve := none } : Row).Bounded := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  intro amount impossible
  cases impossible

end Row

theorem sending_capacity (s : Sending.State) (action : Sending.Action) :
    (Sending.call s action).2.stream.capacity = s.stream.capacity := by
  cases action <;>
    simp only [Sending.call, Sending.outcome, Sending.reserve, Sending.write,
      Sending.commit, Sending.pullGrant, Sending.pullData, Sending.release]
  all_goals repeat first | rfl | split

inductive Kind where
  | localBidi | localUni | peerBidi | peerUni
  deriving DecidableEq, Repr

def Kind.direction : Kind → Direction
  | .localBidi | .peerBidi => .bidi
  | .localUni | .peerUni => .uni

def Kind.local : Kind → Bool
  | .localBidi | .localUni => true
  | .peerBidi | .peerUni => false

def Kind.ofDirection (isLocal : Bool) : Direction → Kind
  | .bidi => if isLocal then .localBidi else .peerBidi
  | .uni => if isLocal then .localUni else .peerUni

def Kind.tag (server : Bool) (kind : Kind) : Nat :=
  (if server == kind.local then 1 else 0) + (if kind.direction = .uni then 2 else 0)

def Kind.ofStream (server : Bool) (stream : Nat) : Kind :=
  let isLocal := (stream % 2 == 1) == server
  Kind.ofDirection isLocal (if stream % 4 < 2 then .bidi else .uni)

structure Tables where
  localBidi : Space Row
  localUni : Space Row
  peerBidi : Space Row
  peerUni : Space Row
  deriving Repr

def Tables.get (s : Tables) : Kind → Space Row
  | .localBidi => s.localBidi
  | .localUni => s.localUni
  | .peerBidi => s.peerBidi
  | .peerUni => s.peerUni

def Tables.put (s : Tables) (kind : Kind) (value : Space Row) : Tables :=
  match kind with
  | .localBidi => { s with localBidi := value }
  | .localUni => { s with localUni := value }
  | .peerBidi => { s with peerBidi := value }
  | .peerUni => { s with peerUni := value }

def Tables.weight (s : Tables) (f : Row → Nat) : Nat :=
  s.localBidi.weight f + s.localUni.weight f + s.peerBidi.weight f + s.peerUni.weight f

theorem Tables.member_weight (s : Tables) (kind : Kind) (f : Row → Nat) (row : Nat × Row)
    (member : row ∈ (s.get kind).rows) : f row.2 ≤ s.weight f := by
  have localWeight := Space.member_weight f row member
  cases kind <;> simp only [Tables.get, Tables.weight] at localWeight ⊢ <;> omega

theorem Tables.put_weight (s : Tables) (kind : Kind) (table : Space Row) (f : Row → Nat) :
    (s.put kind table).weight f + (s.get kind).weight f = s.weight f + table.weight f := by
  cases kind <;> simp only [put, get, weight] <;> omega

theorem Tables.put_get (s : Tables) (kind : Kind) (table : Space Row) :
    (s.put kind table).get kind = table := by cases kind <;> rfl

theorem Tables.put_other (s : Tables) (kind other : Kind) (table : Space Row)
    (different : other ≠ kind) : (s.put kind table).get other = s.get other := by
  cases kind <;> cases other <;> try rfl
  all_goals exact False.elim (different rfl)

theorem Tables.put_each (s : Tables) (kind : Kind) (table : Space Row)
    (P : Kind → Space Row → Prop) (before : ∀ k, P k (s.get k))
    (changed : P kind table) : ∀ k, P k ((s.put kind table).get k) := by
  intro k
  by_cases same : k = kind
  · subst k
    rw [put_get]
    exact changed
  · rw [put_other s kind k table same]
    exact before k

structure Configuration where
  server : Bool
  localBidi : Nat
  localUni : Nat
  peerBidi : Nat
  peerUni : Nat
  receiveWindow : Nat
  sendWindow : Nat
  receiveConnectionWindow : Nat
  sendLocalBidiLimit : Nat
  sendPeerBidiLimit : Nat
  sendUniLimit : Nat
  sendConnectionLimit : Nat
  deriving Repr

/-- RFC 9000 section 18.2: the peer's bidi-remote parameter applies to
locally initiated streams, and its bidi-local parameter to peer-initiated
streams. A receive-only unidirectional stream has no send credit. -/
def Configuration.sendLimit (config : Configuration) : Kind → Nat
  | .localBidi => config.sendLocalBidiLimit
  | .peerBidi => config.sendPeerBidiLimit
  | .localUni => config.sendUniLimit
  | .peerUni => 0

structure State where
  config : Configuration
  epoch : Nat := 0
  tables : Tables
  opening : OpeningPair
  receiving : ReceiveAccount
  sending : SendCredit
  publishedConnection : Nat
  publishedPeerBidi : Nat
  publishedPeerUni : Nat
  retiredReceived : Nat := 0
  retiredConsumed : Nat := 0
  retiredSent : Nat := 0
  closed : Option CloseCause := none
  closeTaken : Bool := false
  deriving Repr

namespace State

def configuredCapacity (config : Configuration) : Kind → Nat
  | .localBidi => config.localBidi
  | .localUni => config.localUni
  | .peerBidi => config.peerBidi
  | .peerUni => config.peerUni

def Sized (s : State) : Prop :=
  ∀ kind, (s.tables.get kind).Bounded ∧ (s.tables.get kind).Names ∧
    (s.tables.get kind).capacity = configuredCapacity s.config kind

def RowsBounded (s : State) : Prop :=
  ∀ kind row, row ∈ (s.tables.get kind).rows → row.2.Bounded

structure Resources (s : State) : Prop where
  rows : s.RowsBounded
  receiving : s.receiving.Bounded
  sending : s.sending.Bounded

def initial (config : Configuration) : State :=
  { config
    tables := ⟨.initial config.localBidi, .initial config.localUni,
      .initial config.peerBidi, .initial config.peerUni⟩
    opening := .initial config.server
    receiving := .initial config.receiveConnectionWindow
    sending := .initial config.sendConnectionLimit
    publishedConnection := min config.receiveConnectionWindow (streamBound - 1)
    publishedPeerBidi := min config.peerBidi nameBound
    publishedPeerUni := min config.peerUni nameBound }

def freshRow (s : State) (kind : Kind) (ordinal : Nat) : Row :=
  let key : Key := ⟨s.epoch, 4 * ordinal + kind.tag s.config.server⟩
  let row := Row.initial key s.config.receiveWindow s.config.sendWindow (s.config.sendLimit kind)
  match kind with
  | .localUni => { row with receiveEnd := some ⟨0, .finished⟩, receiveEndTaken := true }
  | .peerUni => { row with sendEnded := true }
  | _ => row

def locate (s : State) (key : Key) : Option (Kind × Nat × Row) :=
  if key.epoch ≠ s.epoch ∨ streamBound ≤ key.stream then none
  else
    let kind := Kind.ofStream s.config.server key.stream
    let rows := (s.tables.get kind).rows
    match rows.findIdx? (fun row => row.1 == key.stream / 4) with
    | none => none
    | some index => match rows[index]? with
      | none => none
      | some (_, row) => if row.receive.key = key then some (kind, index, row) else none

def putRow (s : State) (kind : Kind) (index : Nat) (row : Row) : State :=
  { s with tables := s.tables.put kind ((s.tables.get kind).update index row) }

theorem locate_found {s : State} {key : Key} {kind : Kind} {index : Nat} {row : Row}
    (located : s.locate key = some (kind, index, row)) :
    ∃ ordinal, (s.tables.get kind).rows[index]? = some (ordinal, row) := by
  unfold locate at located
  split at located
  · cases located
  dsimp only at located
  split at located
  · cases located
  split at located
  · cases located
  rename_i pair found
  split at located
  · cases located
    exact ⟨_, found⟩
  · cases located

theorem putRow_weight (s : State) (kind : Kind) (index : Nat) (row : Row)
    (old : Nat × Row) (found : (s.tables.get kind).rows[index]? = some old) (f : Row → Nat) :
    (s.putRow kind index row).tables.weight f + f old.2 = s.tables.weight f + f row := by
  have table := Space.update_weight index row f old found
  have all := Tables.put_weight s.tables kind ((s.tables.get kind).update index row) f
  change (s.tables.put kind ((s.tables.get kind).update index row)).weight f + _ = _
  omega

/-- These equalities connect physical live rows to cumulative wire counters.
Retired sums retain numeric charge, never fields or stream tombstones. -/
structure Accounted (s : State) : Prop where
  receive : s.receiving.credit.used = s.retiredReceived + s.tables.weight (fun row => row.receive.credit.used)
  consumed : s.receiving.consumed = s.retiredConsumed + s.tables.weight (fun row => row.receive.released)
  send : s.sending.credit.used = s.retiredSent + s.tables.weight (fun row => row.send.credit.used)
  reserved : s.sending.reserved = s.tables.weight (fun row => row.send.reserved)

theorem initial_accounted (config : Configuration) : (initial config).Accounted := by
  constructor <;> rfl

theorem initial_sized (config : Configuration) : (initial config).Sized := by
  intro kind
  cases kind <;> exact ⟨Space.initial_bounded _, Space.initial_names _, rfl⟩

theorem putRow_sized {s : State} (h : s.Sized) (kind : Kind) (index : Nat) (row : Row) :
    (s.putRow kind index row).Sized := by
  apply Tables.put_each s.tables kind _
    (fun k table => table.Bounded ∧ table.Names ∧ table.capacity = configuredCapacity s.config k) h
  exact ⟨Space.update_bounded (h kind).1 _ _, Space.update_names (h kind).2.1 _ _, (h kind).2.2⟩

theorem grow_sized {s : State} (h : s.Sized) (kind : Kind) (ordinal : Nat)
    {table : Space Row} (grown : (s.tables.get kind).grow ordinal (s.freshRow kind) = some table) :
    ({ s with tables := s.tables.put kind table } : State).Sized := by
  apply Tables.put_each s.tables kind _
    (fun k table => table.Bounded ∧ table.Names ∧ table.capacity = configuredCapacity s.config k) h
  exact ⟨Space.grow_bounded (h kind).1 _ _ grown, Space.grow_names (h kind).2.1 _ _ grown,
    (Space.grow_capacity grown).trans (h kind).2.2⟩

theorem initial_resources (config : Configuration) : (initial config).Resources := by
  refine ⟨?_, ReceiveAccount.initial_bounded _, SendCredit.initial_bounded _⟩
  intro kind row member
  cases kind <;> cases member

theorem freshRow_bounded (s : State) (kind : Kind) (ordinal : Nat) : (s.freshRow kind ordinal).Bounded := by
  have base := Row.initial_bounded
    (⟨s.epoch, 4 * ordinal + kind.tag s.config.server⟩ : Key)
    s.config.receiveWindow s.config.sendWindow (s.config.sendLimit kind)
  cases kind <;> try exact base
  refine ⟨base.1, base.2.1, base.2.2.1, base.2.2.2.1, base.2.2.2.2.1, ?_, base.2.2.2.2.2.2⟩
  intro ending ended
  cases ended
  exact ⟨rfl, trivial⟩

theorem putRow_rows {s : State} (h : s.RowsBounded) (kind : Kind) (index : Nat) (row : Row)
    (bounded : row.Bounded) : (s.putRow kind index row).RowsBounded := by
  apply Tables.put_each s.tables kind _ (fun _ table => ∀ row ∈ table.rows, row.2.Bounded) h
  exact Space.update_rows index row (fun _ row => row.Bounded) (h kind) (fun _ _ => bounded)

theorem grow_resources {s : State} (h : s.Resources) (kind : Kind) (ordinal : Nat)
    {table : Space Row} (grown : (s.tables.get kind).grow ordinal (s.freshRow kind) = some table) :
    ({ s with tables := s.tables.put kind table } : State).Resources := by
  refine ⟨?_, h.receiving, h.sending⟩
  apply Tables.put_each s.tables kind _ (fun _ table => ∀ row ∈ table.rows, row.2.Bounded) h.rows
  exact Space.grow_rows grown (fun _ row => row.Bounded) (h.rows kind)
    (fun n _ => freshRow_bounded s kind n)

theorem replace_resources {s : State} (h : s.Resources) (kind : Kind) (index : Nat) (row : Row)
    (bounded : row.Bounded) (receiving : ReceiveAccount) (sending : SendCredit)
    (receiveBounded : receiving.Bounded) (sendBounded : sending.Bounded) :
    ({ (s.putRow kind index row) with receiving, sending } : State).Resources :=
  ⟨putRow_rows h.rows kind index row bounded, receiveBounded, sendBounded⟩

theorem located_bounded {s : State} (h : s.RowsBounded)
    {key : Key} {kind : Kind} {index : Nat} {row : Row}
    (located : s.locate key = some (kind, index, row)) : row.Bounded := by
  obtain ⟨ordinal, found⟩ := locate_found located
  exact h kind (ordinal, row) (List.mem_of_getElem? found)

theorem located_compatible {s : State} (h : s.Accounted)
    {key : Key} {kind : Kind} {index : Nat} {row : Row}
    (located : s.locate key = some (kind, index, row)) : row.send.Compatible s.sending := by
  obtain ⟨ordinal, found⟩ := locate_found located
  have amount := Tables.member_weight s.tables kind (fun r => r.send.reserved)
    (ordinal, row) (List.mem_of_getElem? found)
  change row.send.reserved ≤ s.sending.reserved
  rw [h.reserved]
  exact amount

theorem sendRow_resources {s : State} (h : s.Resources) (accounted : s.Accounted)
    {key : Key} {kind : Kind} {index : Nat} {row : Row}
    (located : s.locate key = some (kind, index, row)) (action : Sending.Action) :
    ({ row with send := (Sending.call ⟨row.send, s.sending⟩ action).2.stream } : Row).Bounded ∧
    (Sending.call ⟨row.send, s.sending⟩ action).2.connection.Bounded := by
  have bounded := located_bounded h.rows located
  have after := Sending.call_bounded (s := ⟨row.send, s.sending⟩)
    ⟨bounded.2.2.1, h.sending, located_compatible accounted located⟩ action
  exact ⟨Row.replaceSend_bounded bounded _ after.1 (Sending.call_key _ _) (sending_capacity _ _), after.2.1⟩

theorem replace_accounted {s : State} (h : s.Accounted)
    (kind : Kind) (index : Nat) (old : Nat × Row) (row : Row)
    (found : (s.tables.get kind).rows[index]? = some old)
    (receiving : ReceiveAccount) (sending : SendCredit)
    (received : receiving.credit.used + old.2.receive.credit.used = s.receiving.credit.used + row.receive.credit.used)
    (consumed : receiving.consumed + old.2.receive.released = s.receiving.consumed + row.receive.released)
    (sent : sending.credit.used + old.2.send.credit.used = s.sending.credit.used + row.send.credit.used)
    (reserved : sending.reserved + old.2.send.reserved = s.sending.reserved + row.send.reserved) :
    ({ (s.putRow kind index row) with receiving, sending } : State).Accounted := by
  have rx := putRow_weight s kind index row old found (fun r => r.receive.credit.used)
  have consumedWeight := putRow_weight s kind index row old found (fun r => r.receive.released)
  have tx := putRow_weight s kind index row old found (fun r => r.send.credit.used)
  have reservedWeight := putRow_weight s kind index row old found (fun r => r.send.reserved)
  rcases h with ⟨hrx, hconsumed, htx, hreserved⟩
  constructor <;> dsimp only
  · change receiving.credit.used = s.retiredReceived + (s.putRow kind index row).tables.weight _
    omega
  · change receiving.consumed = s.retiredConsumed + (s.putRow kind index row).tables.weight _
    omega
  · change sending.credit.used = s.retiredSent + (s.putRow kind index row).tables.weight _
    omega
  · change sending.reserved = (s.putRow kind index row).tables.weight _
    omega

theorem received_le_charge {row : Row} (h : row.Bounded) : row.receive.released ≤ row.receive.credit.used := by
  have released := h.1.2.2.2.2.2.2.2.1
  have charged := h.2.1.1
  omega

theorem putRow_accounted {s : State} (h : s.Accounted)
    {key : Key} {kind : Kind} {index : Nat} {old : Row}
    (located : s.locate key = some (kind, index, old)) (row : Row)
    (received : row.receive.credit.used = old.receive.credit.used)
    (consumed : row.receive.released = old.receive.released)
    (sent : row.send.credit.used = old.send.credit.used)
    (reserved : row.send.reserved = old.send.reserved) : (s.putRow kind index row).Accounted := by
  obtain ⟨ordinal, found⟩ := locate_found located
  apply replace_accounted h kind index (ordinal, old) row found s.receiving s.sending
  · dsimp only; rw [received]
  · dsimp only; rw [consumed]
  · dsimp only; rw [sent]
  · dsimp only; rw [reserved]

theorem grow_accounted {s : State} (h : s.Accounted) (kind : Kind) (ordinal : Nat)
    {table : Space Row} (grown : (s.tables.get kind).grow ordinal (s.freshRow kind) = some table) :
    ({ s with tables := s.tables.put kind table } : State).Accounted := by
  have rx := Space.grow_weight_zero ordinal (s.freshRow kind) (fun row => row.receive.credit.used)
    (by intro n; cases kind <;> rfl) grown
  have used := Space.grow_weight_zero ordinal (s.freshRow kind) (fun row => row.receive.released)
    (by intro n; cases kind <;> rfl) grown
  have tx := Space.grow_weight_zero ordinal (s.freshRow kind) (fun row => row.send.credit.used)
    (by intro n; cases kind <;> rfl) grown
  have reserved := Space.grow_weight_zero ordinal (s.freshRow kind) (fun row => row.send.reserved)
    (by intro n; cases kind <;> rfl) grown
  have allRx := Tables.put_weight s.tables kind table (fun row => row.receive.credit.used)
  have allUsed := Tables.put_weight s.tables kind table (fun row => row.receive.released)
  have allTx := Tables.put_weight s.tables kind table (fun row => row.send.credit.used)
  have allReserved := Tables.put_weight s.tables kind table (fun row => row.send.reserved)
  rcases h with ⟨hrx, hused, htx, hreserved⟩
  constructor <;> dsimp only <;> omega

end State

inductive Answer where
  | accepted | blocked | quiet
  | refused (reason : Refusal)
  | protocol (cause : CloseCause)
  deriving DecidableEq, Repr

inductive Notice where
  | answer (answer : Answer)
  | opening (notice : Opening.Observation)
  | peerOpened (key : Key)
  | receive (notice : Receiving.Observation)
  | send (notice : Sending.Observation)
  | discardReceive (delivery : Receiving.Delivery)
  | discardSend (delivery : Sending.Delivery)
  | ended (key : Key) (ending : StreamEnd)
  | stopped (key : Key) (code : Nat)
  | wireEnd (key : Key) (ending : StreamEnd)
  | wireStop (key : Key) (code : Nat)
  | streamCredit (key : Key) (maximum : Nat)
  | connectionCredit (maximum : Nat)
  | peerCredit (direction : Direction) (maximum : Nat)
  | closed (cause : CloseCause)
  deriving DecidableEq, Repr

namespace State

def fail (s : State) (cause : CloseCause) : Notice × State :=
  (.answer (.protocol cause),
    if s.closed.isSome then s else { s with closed := some cause, opening := (s.opening.call .close).2 })

theorem fail_accounted {s : State} (h : s.Accounted) (cause : CloseCause) :
    (s.fail cause).2.Accounted := by
  unfold fail
  split <;> exact ⟨h.receive, h.consumed, h.send, h.reserved⟩

theorem fail_resources {s : State} (h : s.Resources) (cause : CloseCause) :
    (s.fail cause).2.Resources := by
  unfold fail
  split <;> exact ⟨h.rows, h.receiving, h.sending⟩

theorem fail_sized {s : State} (h : s.Sized) (cause : CloseCause) : (s.fail cause).2.Sized := by
  unfold fail
  split <;> exact h

def requestOpen (s : State) (request : OpenRequest) : Notice × State :=
  let result := s.opening.call (.request request)
  (.opening result.1, { s with opening := result.2 })

def openCredit (s : State) (direction : Direction) (maximum : Nat) : Notice × State :=
  let result := s.opening.call (.credit direction maximum)
  (.opening result.1, { s with opening := result.2 })

/-- Local row storage is checked before successful allocation. Failure
completion remains available at name exhaustion and after close. -/
def completeOpen (s : State) (direction : Direction) : Notice × State :=
  let kind := Kind.ofDirection true direction
  let table := s.tables.get kind
  let opening := s.opening.get direction
  if opening.notice.isSome then (.answer .quiet, s)
  else
  let completed := opening.complete
  match completed.2.notice with
  | some (.opened _ key) =>
    if table.next ≠ key.stream / 4 ∨ table.limit ≤ table.next then (.answer .blocked, s)
    else match table.grow table.next (s.freshRow kind) with
      | none => (.answer .blocked, s)
      | some grown =>
        (.opening (.step completed.1), { s with
          tables := s.tables.put kind grown
          opening := s.opening.put direction completed.2 })
  | _ => (.opening (.step completed.1), { s with opening := s.opening.put direction completed.2 })

def pullOpen (s : State) (direction : Direction) : Notice × State :=
  let taken := (s.opening.get direction).take
  let next := { s with opening := s.opening.put direction taken.2 }
  match taken.1 with
  | some (.opened _ key) =>
    match s.locate key with
    | none => (.answer (.refused .missing), s)
    | some (kind, index, row) =>
      (.opening (.taken taken.1), next.putRow kind index { row with announced := true })
  | _ => (.opening (.taken taken.1), next)

/-- Peer stream ordinals consume previously advertised slots. Implicit
lower streams retain interval liabilities; only active streams get rows. -/
def discover (s : State) (key : Key) : Notice × State :=
  if s.closed.isSome then (.answer (.refused .closed), s)
  else if key.epoch ≠ s.epoch ∨ streamBound ≤ key.stream then (.answer (.refused .stale), s)
  else
    let kind := Kind.ofStream s.config.server key.stream
    if kind.local then s.fail (.transport 5)
    else if (match kind.direction with | .bidi => s.publishedPeerBidi | .uni => s.publishedPeerUni) ≤ key.stream / 4 then
      s.fail (.transport 4)
    else match (s.tables.get kind).grow (key.stream / 4) (s.freshRow kind) with
      | none => s.fail (.transport 4)
      | some grown =>
        let next := { s with tables := s.tables.put kind grown }
        match next.locate key with
        | none => (.answer .quiet, next)
        | some (kind, index, row) =>
          (.answer .accepted, next.putRow kind index { row with active := true })

def pullPeerOpen (s : State) (key : Key) : Notice × State :=
  if s.closed.isSome then (.answer .quiet, s)
  else match s.locate key with
  | none => (.answer (.refused .missing), s)
  | some (kind, index, row) =>
    if kind.local || row.announced || !row.active then (.answer .quiet, s)
    else (.peerOpened key, s.putRow kind index { row with announced := true })

def receiveCall (s : State) (key : Key) (operation : Row.ReceiveOperation) : Notice × State :=
  match s.locate key with
  | none => (.answer (.refused .missing), s)
  | some (kind, index, row) =>
    if !row.announced then (.answer .blocked, s)
    else if kind = .localUni then (.answer (.refused .invalid), s)
    else if (s.closed.isSome || row.receiveStopped) && operation.needsLive then
      (.answer (.refused .closed), s)
    else
      let result := row.receiveCall operation
      let returned := result.2.receive.released - row.receive.released
      match s.receiving.consume returned with
      | none => (.answer (.refused .invalid), s)
      | some receiving =>
        let notice := match result.1 with
          | .data (some delivery) =>
            if s.closed.isSome || row.receiveStopped || row.receive.closed then .discardReceive delivery
            else .receive result.1
          | _ => .receive result.1
        (notice, { (s.putRow kind index result.2) with receiving })

def receiveData (s : State) (key : Key) (segment : ByteStream.OffsetData UInt8) : Notice × State :=
  if s.closed.isSome then (.answer (.refused .closed), s)
  else match s.locate key with
    | none => (.answer (.refused .missing), s)
    | some (kind, index, row) =>
      if kind = .localUni then s.fail (.transport 5)
      else if row.publishedReceive < segment.stop ∨
          s.publishedConnection < s.receiving.credit.used + (segment.stop - row.receive.credit.used) then
        s.fail (.transport 3)
      else if row.beyondFinal segment.stop then
        s.fail (.transport 6)
      else match row.store segment with
        | none => s.fail (.transport 3)
        | some stored =>
          match s.receiving.charge row.receive.credit.used segment.stop with
          | none => s.fail (.transport 3)
          | some receiving =>
            (.answer .accepted, { (s.putRow kind index stored) with receiving })

def receiveEnd (s : State) (key : Key) (ending : StreamEnd) : Notice × State :=
  if s.closed.isSome then (.answer (.refused .closed), s)
  else match s.locate key with
    | none => (.answer (.refused .missing), s)
    | some (kind, index, row) =>
      if kind = .localUni then s.fail (.transport 5)
      else if row.publishedReceive < ending.finalSize ∨
          s.publishedConnection < s.receiving.credit.used + (ending.finalSize - row.receive.credit.used) then
        s.fail (.transport 3)
      else if row.receive.credit.limit < ending.finalSize then s.fail (.transport 3)
      else match row.endReceive ending with
        | none => s.fail (.transport 6)
        | some ended =>
          match s.receiving.charge row.receive.credit.used ending.finalSize with
          | none => s.fail (.transport 3)
          | some receiving =>
            (.answer .accepted, { (s.putRow kind index ended) with receiving })

def pullEnd (s : State) (key : Key) : Notice × State :=
  match s.locate key with
  | none => (.answer (.refused .missing), s)
  | some (kind, index, row) =>
    let result := row.pullEnd
    match result.1 with
    | none => (.answer .quiet, s)
    | some ending => (.ended key ending, s.putRow kind index result.2)

def reserve (s : State) (key : Key) (amount : Nat) : Notice × State :=
  if s.closed.isSome then (.answer (.refused .closed), s)
  else match s.locate key with
    | none => (.answer (.refused .missing), s)
    | some (kind, index, row) =>
      if kind = .peerUni then (.answer (.refused .invalid), s)
      else if !row.announced then (.answer .blocked, s)
      else if row.sendEnded then (.answer (.refused .closed), s)
      else if amount = 0 ∨ row.send.capacity < amount then (.answer (.refused .invalid), s)
      else if counterBound ≤ row.send.next then (.answer (.refused .exhausted), s)
      else if row.pendingReserve.isSome || (match row.send.slot with | .idle => false | _ => true) then
        (.answer .blocked, s)
      else (.answer .accepted, s.putRow kind index { row with pendingReserve := some amount })

/-- Only the chosen stream competes for actual peer credit. A blocked
request stays in its pre-admitted row slot and emits no repeated notice. -/
def grant (s : State) (key : Key) : Notice × State :=
  if s.closed.isSome then (.answer (.refused .closed), s)
  else match s.locate key with
    | none => (.answer (.refused .missing), s)
    | some (kind, index, row) =>
      match row.pendingReserve with
      | none => (.answer .quiet, s)
      | some amount =>
        let result := row.send.reserve s.sending amount
        if result.answer = .blocked then (.answer .quiet, s)
        else
          let row := { row with send := result.stream, pendingReserve := none }
          (.send (.answer result.answer), { (s.putRow kind index row) with sending := result.connection })

inductive SendOperation where
  | pullGrant
  | write (token : Token) (bytes : Bytes)
  | commit (token : Token)
  | pullData
  | release (token : Token)
  | credit (maximum : Nat)
  deriving DecidableEq, Repr

def SendOperation.action : SendOperation → Sending.Action
  | .pullGrant => .pullGrant
  | .write token bytes => .write token bytes
  | .commit token => .commit token
  | .pullData => .pullData
  | .release token => .release token
  | .credit maximum => .streamCredit maximum

theorem SendOperation.accounted (operation : SendOperation) (stream : Sending) (connection : SendCredit)
    (compatible : stream.Compatible connection) :
    let next := (Sending.call ⟨stream, connection⟩ operation.action).2
    next.connection.credit.used + stream.credit.used = connection.credit.used + next.stream.credit.used ∧
    next.connection.reserved + stream.reserved = connection.reserved + next.stream.reserved := by
  cases operation with
  | write token bytes =>
    have actual := Sending.write_accounted compatible token bytes
    exact ⟨actual.2.2, actual.2.1⟩
  | commit token =>
    have actual := Sending.commit_accounted compatible token
    exact ⟨actual.2.2, actual.2.1⟩
  | credit maximum => exact ⟨rfl, rfl⟩
  | pullGrant =>
    simp only [SendOperation.action, Sending.call]
    constructor
    · unfold Sending.pullGrant
      split <;> rfl
    · rw [Sending.pullGrant_reserved]
  | pullData =>
    simp only [SendOperation.action, Sending.call]
    constructor
    · unfold Sending.pullData
      split <;> rfl
    · rw [Sending.pullData_reserved]
  | release token =>
    simp only [SendOperation.action, Sending.call]
    constructor
    · unfold Sending.release
      split <;> try rfl
      split <;> rfl
    · rw [Sending.release_reserved]

def sendCall (s : State) (key : Key) (operation : SendOperation) : Notice × State :=
  match s.locate key with
  | none => (.answer (.refused .missing), s)
  | some (kind, index, row) =>
    if kind = .peerUni then (.answer (.refused .invalid), s)
    else if !row.announced then (.answer .blocked, s)
    else if (s.closed.isSome || row.sendEnded) &&
        (match operation with | .pullGrant | .write _ _ | .commit _ => true | _ => false) then
      (.answer (.refused .closed), s)
    else
      let result := Sending.call ⟨row.send, s.sending⟩ operation.action
      let notice := match result.1 with
        | .data (some delivery) =>
          if s.closed.isSome || row.send.closed then .discardSend delivery else .send result.1
        | _ => .send result.1
      (notice, { (s.putRow kind index { row with send := result.2.stream }) with
        sending := result.2.connection })

def sendCredit (s : State) (maximum : Nat) : Notice × State :=
  if streamBound ≤ maximum then (.answer (.refused .invalid), s)
  else (.answer .accepted, { s with sending := s.sending.raise maximum })

def finishSend (s : State) (key : Key) (cause : EndCause) : Notice × State :=
  if s.closed.isSome then (.answer (.refused .closed), s)
  else match s.locate key with
  | none => (.answer (.refused .missing), s)
  | some (kind, index, row) =>
    if kind = .peerUni then (.answer (.refused .invalid), s)
    else match cause with
      | .finished =>
        if row.sendEnded then (.answer .quiet, s)
        else if row.pendingReserve.isSome || (match row.send.slot with | .idle => false | _ => true) then
          (.answer .blocked, s)
        else (.answer .accepted, s.putRow kind index { row with sendEnded := true, wireEnd := some cause })
      | .reset code =>
        if streamBound ≤ code then (.answer (.refused .invalid), s)
        else if row.send.closed then (.answer .quiet, s)
        else
          let result := row.send.close s.sending
          (.answer .accepted, { (s.putRow kind index { row with
            send := result.stream
            pendingReserve := none
            sendEnded := true
            wireEnd := some cause }) with sending := result.connection })

def pullSendEnd (s : State) (key : Key) : Notice × State :=
  if s.closed.isSome then (.answer .quiet, s)
  else match s.locate key with
  | none => (.answer (.refused .missing), s)
  | some (kind, index, row) =>
    match row.wireEnd with
    | none => (.answer .quiet, s)
    | some cause =>
      (.wireEnd key ⟨row.send.credit.used, cause⟩, s.putRow kind index { row with wireEnd := none })

def stopReceive (s : State) (key : Key) (code : Nat) : Notice × State :=
  if s.closed.isSome then (.answer (.refused .closed), s)
  else if streamBound ≤ code then (.answer (.refused .invalid), s)
  else match s.locate key with
    | none => (.answer (.refused .missing), s)
    | some (kind, index, row) =>
      if kind = .localUni then (.answer (.refused .invalid), s)
      else if row.receiveStopped then (.answer .quiet, s)
      else (.answer .accepted, s.putRow kind index { row with
        receive := row.receive.cancelRead.2
        receiveStopped := true
        wireStop := some code })

def pullStop (s : State) (key : Key) : Notice × State :=
  if s.closed.isSome then (.answer .quiet, s)
  else match s.locate key with
  | none => (.answer (.refused .missing), s)
  | some (kind, index, row) =>
    match row.wireStop with
    | none => (.answer .quiet, s)
    | some code => (.wireStop key code, s.putRow kind index { row with wireStop := none })

def peerStop (s : State) (key : Key) (code : Nat) : Notice × State :=
  if s.closed.isSome then (.answer (.refused .closed), s)
  else if streamBound ≤ code then (.answer (.refused .invalid), s)
  else match s.locate key with
    | none => (.answer (.refused .missing), s)
    | some (kind, index, row) =>
      if kind = .peerUni then s.fail (.transport 5)
      else if row.stopped.isSome then (.answer .quiet, s)
      else
        let result := row.send.close s.sending
        (.answer .accepted, { (s.putRow kind index { row with
          send := result.stream
          pendingReserve := none
          sendEnded := true
          wireEnd := some (.reset code)
          stopped := some code }) with sending := result.connection })

def pullStopped (s : State) (key : Key) : Notice × State :=
  match s.locate key with
  | none => (.answer (.refused .missing), s)
  | some (kind, index, row) =>
    if row.stoppedTaken || !row.announced then (.answer .quiet, s)
    else match row.stopped with
      | none => (.answer .quiet, s)
      | some code => (.stopped key code, s.putRow kind index { row with stoppedTaken := true })

def close (s : State) (cause : CloseCause) : Notice × State :=
  if (match cause with
      | .application code | .transport code => decide (streamBound ≤ code)
      | .tls alert => decide (256 ≤ alert)
      | _ => false) then (.answer (.refused .invalid), s)
  else if s.closed.isSome then (.answer .quiet, s)
  else (.answer .accepted, { s with closed := some cause, opening := (s.opening.call .close).2 })

def pullClose (s : State) : Notice × State :=
  if s.closeTaken then (.answer .quiet, s)
  else match s.closed with
    | none => (.answer .quiet, s)
    | some cause => (.closed cause, { s with closeTaken := true })

/-- Connection closure ends protocol traffic immediately. Cleanup is a
bounded row operation and retains exposed leases for later return. -/
def cleanup (s : State) (key : Key) : Notice × State :=
  if s.closed.isNone then (.answer (.refused .invalid), s)
  else match s.locate key with
    | none => (.answer (.refused .missing), s)
    | some (kind, index, row) =>
      let result := row.send.close s.sending
      (.answer .accepted, { (s.putRow kind index { row with
        send := result.stream
        receive := row.receive.close
        pendingReserve := none
        sendEnded := true
        wireEnd := none
        wireStop := none }) with sending := result.connection })

def retire (s : State) (key : Key) : Notice × State :=
  match s.locate key with
  | none => (.answer (.refused .missing), s)
  | some (kind, index, row) =>
    if !(row.retirable || (s.closed.isSome && s.closeTaken && row.cleaned)) then (.answer .blocked, s)
    else
      let remainder := row.receive.credit.used - row.receive.released
      match s.receiving.consume remainder, (s.tables.get kind).retire index with
      | some receiving, some table =>
        (.answer .accepted, { s with
          tables := s.tables.put kind table
          receiving
          retiredReceived := s.retiredReceived + row.receive.credit.used
          retiredConsumed := s.retiredConsumed + row.receive.credit.used
          retiredSent := s.retiredSent + row.send.credit.used })
      | _, _ => (.answer (.refused .invalid), s)

/-- Internal renewal reserves liability first. Only this actual lower-outlet
transfer advertises it. RFC 9000 section 3.3 forbids MAX_STREAM_DATA after
the receiving side leaves Recv; a known final size therefore disables it. -/
def publishStreamCredit (s : State) (key : Key) : Notice × State :=
  if s.closed.isSome then (.answer .quiet, s)
  else match s.locate key with
    | none => (.answer (.refused .missing), s)
    | some (kind, index, row) =>
      if kind = .localUni ∨ row.receiveEnd.isSome ∨ row.receiveStopped then (.answer .quiet, s)
      else
        let maximum := row.receive.credit.limit.toNat
        if maximum ≤ row.publishedReceive then (.answer .quiet, s)
        else (.streamCredit key maximum,
          s.putRow kind index { row with publishedReceive := maximum })

def publishConnectionCredit (s : State) : Notice × State :=
  if s.closed.isSome then (.answer .quiet, s)
  else
    let maximum := s.receiving.credit.limit.toNat
    if maximum ≤ s.publishedConnection then (.answer .quiet, s)
    else (.connectionCredit maximum, { s with publishedConnection := maximum })

def publishPeerCredit (s : State) (direction : Direction) : Notice × State :=
  if s.closed.isSome then (.answer .quiet, s)
  else
    let maximum := (s.tables.get (Kind.ofDirection false direction)).limit
    let published := match direction with | .bidi => s.publishedPeerBidi | .uni => s.publishedPeerUni
    if maximum ≤ published then (.answer .quiet, s)
    else (.peerCredit direction maximum, match direction with
      | .bidi => { s with publishedPeerBidi := maximum }
      | .uni => { s with publishedPeerUni := maximum })

theorem receiveCall_resources {s : State} (h : s.Resources) (key : Key)
    (operation : Row.ReceiveOperation) : (s.receiveCall key operation).2.Resources := by
  unfold receiveCall
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split <;> try exact h
    split <;> try exact h
    split <;> try exact h
    cases consumed : s.receiving.consume ((row.receiveCall operation).2.receive.released - row.receive.released) with
    | none => exact h
    | some receiving =>
      exact replace_resources h kind index _
        (Row.receiveCall_bounded (located_bounded h.rows located) operation) receiving s.sending
        (ReceiveAccount.consume_bounded h.receiving _ consumed) h.sending

theorem receiveData_resources {s : State} (h : s.Resources) (key : Key)
    (segment : ByteStream.OffsetData UInt8) : (s.receiveData key segment).2.Resources := by
  unfold receiveData
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact fail_resources h _
    split
    · exact fail_resources h _
    split
    · exact fail_resources h _
    cases stored : row.store segment with
    | none => exact fail_resources h _
    | some next =>
      cases charged : s.receiving.charge row.receive.credit.used segment.stop with
      | none => exact fail_resources h _
      | some receiving =>
        exact replace_resources h kind index next
          (Row.store_bounded (located_bounded h.rows located) segment stored) receiving s.sending
          (ReceiveAccount.charge_bounded h.receiving _ _ charged) h.sending

theorem receiveEnd_resources {s : State} (h : s.Resources) (key : Key)
    (ending : StreamEnd) : (s.receiveEnd key ending).2.Resources := by
  unfold receiveEnd
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact fail_resources h _
    split
    · exact fail_resources h _
    split
    · exact fail_resources h _
    cases ended : row.endReceive ending with
    | none => exact fail_resources h _
    | some next =>
      cases charged : s.receiving.charge row.receive.credit.used ending.finalSize with
      | none => exact fail_resources h _
      | some receiving =>
        exact replace_resources h kind index next
          (Row.endReceive_bounded (located_bounded h.rows located) ending ended) receiving s.sending
          (ReceiveAccount.charge_bounded h.receiving _ _ charged) h.sending

theorem pullEnd_resources {s : State} (h : s.Resources) (key : Key) :
    (s.pullEnd key).2.Resources := by
  unfold pullEnd
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact h
    · exact replace_resources h kind index row.pullEnd.2
        (Row.pullEnd_bounded (located_bounded h.rows located)) s.receiving s.sending h.receiving h.sending

theorem sendCall_resources {s : State} (h : s.Resources) (accounted : s.Accounted)
    (key : Key) (operation : SendOperation) : (s.sendCall key operation).2.Resources := by
  unfold sendCall
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split <;> try exact h
    split <;> try exact h
    by_cases blocked : ((s.closed.isSome || row.sendEnded) &&
        (match operation with | .pullGrant | .write _ _ | .commit _ => true | _ => false)) = true
    · simp only [ite_eq_left blocked]
      exact h
    simp only [ite_eq_right blocked]
    have actual := sendRow_resources h accounted located operation.action
    exact replace_resources h kind index _ actual.1 s.receiving _ h.receiving actual.2

theorem grant_resources {s : State} (h : s.Resources) (accounted : s.Accounted) (key : Key) :
    (s.grant key).2.Resources := by
  unfold grant
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    cases pending : row.pendingReserve with
    | none => exact h
    | some amount =>
      simp only
      split <;> try exact h
      have actual := sendRow_resources h accounted located (.reserve amount)
      exact replace_resources h kind index _ (Row.clearPending_bounded actual.1)
        s.receiving _ h.receiving actual.2

theorem finishSend_resources {s : State} (h : s.Resources) (accounted : s.Accounted)
    (key : Key) (cause : EndCause) : (s.finishSend key cause).2.Resources := by
  unfold finishSend
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split <;> try exact h
    cases cause with
    | finished =>
      simp only
      split <;> try exact h
      by_cases blocked : (row.pendingReserve.isSome ||
          (match row.send.slot with | .idle => false | _ => true)) = true
      · simp only [ite_eq_left blocked]; exact h
      simp only [ite_eq_right blocked]
      apply replace_resources h kind index _ _ s.receiving s.sending h.receiving h.sending
      exact located_bounded (row := row) h.rows located
    | reset code =>
      simp only
      split <;> try exact h
      split <;> try exact h
      have actual := sendRow_resources h accounted located .close
      apply replace_resources h kind index _ _ s.receiving _ h.receiving actual.2
      exact Row.clearPending_bounded actual.1

theorem peerStop_resources {s : State} (h : s.Resources) (accounted : s.Accounted)
    (key : Key) (code : Nat) : (s.peerStop key code).2.Resources := by
  unfold peerStop
  split <;> try exact h
  split <;> try exact h
  rename_i valid
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact fail_resources h _
    split <;> try exact h
    have actual := sendRow_resources h accounted located .close
    have bounded := Row.clearPending_bounded actual.1
    apply replace_resources h kind index _ _ s.receiving _ h.receiving actual.2
    refine ⟨bounded.1, bounded.2.1, bounded.2.2.1, bounded.2.2.2.1,
      bounded.2.2.2.2.1, bounded.2.2.2.2.2.1, ?_⟩
    intro actualCode stopped
    cases stopped
    omega

theorem cleanup_resources {s : State} (h : s.Resources) (accounted : s.Accounted)
    (key : Key) : (s.cleanup key).2.Resources := by
  unfold cleanup
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    have actual := sendRow_resources h accounted located .close
    apply replace_resources h kind index _ _ s.receiving _ h.receiving actual.2
    exact Row.clearPending_bounded (Row.closeReceive_bounded actual.1)

theorem retire_resources {s : State} (h : s.Resources) (key : Key) :
    (s.retire key).2.Resources := by
  unfold retire
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split <;> try exact h
    cases consumed : s.receiving.consume (row.receive.credit.used - row.receive.released) with
    | none => exact h
    | some receiving =>
      cases retired : (s.tables.get kind).retire index with
      | none => exact h
      | some table =>
        refine ⟨?_, ReceiveAccount.consume_bounded h.receiving _ consumed, h.sending⟩
        apply Tables.put_each s.tables kind _ (fun _ table => ∀ row ∈ table.rows, row.2.Bounded) h.rows
        exact Space.retire_rows retired (fun _ row => row.Bounded) (h.rows kind)

theorem completeOpen_resources {s : State} (h : s.Resources) (direction : Direction) :
    (s.completeOpen direction).2.Resources := by
  unfold completeOpen
  dsimp only
  split <;> try exact h
  split
  · split <;> try exact h
    split <;> try exact h
    rename_i table grown
    have bounded := grow_resources h (Kind.ofDirection true direction) _ grown
    exact ⟨bounded.rows, bounded.receiving, bounded.sending⟩
  · exact ⟨h.rows, h.receiving, h.sending⟩

theorem pullOpen_resources {s : State} (h : s.Resources) (direction : Direction) :
    (s.pullOpen direction).2.Resources := by
  unfold pullOpen
  dsimp only
  split
  · cases located : s.locate _ with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      have rows := putRow_rows h.rows kind index { row with announced := true } (located_bounded (row := row) h.rows located)
      exact ⟨rows, h.receiving, h.sending⟩
  · exact ⟨h.rows, h.receiving, h.sending⟩

theorem discover_resources {s : State} (h : s.Resources) (key : Key) :
    (s.discover key).2.Resources := by
  unfold discover
  split <;> try exact h
  split <;> try exact h
  dsimp only
  split
  · exact fail_resources h _
  by_cases unavailable : (match (Kind.ofStream s.config.server key.stream).direction with
      | .bidi => s.publishedPeerBidi | .uni => s.publishedPeerUni) ≤ key.stream / 4
  · simp only [ite_eq_left unavailable]
    exact fail_resources h _
  simp only [ite_eq_right unavailable]
  cases grown : (s.tables.get (Kind.ofStream s.config.server key.stream)).grow
      (key.stream / 4) (s.freshRow (Kind.ofStream s.config.server key.stream)) with
  | none => exact fail_resources h _
  | some table =>
    simp only
    have next := grow_resources h _ _ grown
    cases located : ({ s with tables := s.tables.put (Kind.ofStream s.config.server key.stream) table } : State).locate key with
    | none => exact next
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      apply replace_resources next kind index _ _ _ _ next.receiving next.sending
      exact located_bounded (row := row) next.rows located

theorem completeOpen_accounted {s : State} (h : s.Accounted) (direction : Direction) :
    (s.completeOpen direction).2.Accounted := by
  unfold completeOpen
  dsimp only
  split <;> try exact h
  split
  · split <;> try exact h
    split <;> try exact h
    rename_i table grown
    have accounted := grow_accounted h (Kind.ofDirection true direction) _ grown
    exact ⟨accounted.receive, accounted.consumed, accounted.send, accounted.reserved⟩
  · exact ⟨h.receive, h.consumed, h.send, h.reserved⟩

theorem pullOpen_accounted {s : State} (h : s.Accounted) (direction : Direction) :
    (s.pullOpen direction).2.Accounted := by
  unfold pullOpen
  dsimp only
  split
  · cases located : s.locate _ with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      have old := putRow_accounted h located { row with announced := true } rfl rfl rfl rfl
      exact ⟨old.receive, old.consumed, old.send, old.reserved⟩
  · exact ⟨h.receive, h.consumed, h.send, h.reserved⟩

theorem discover_accounted {s : State} (h : s.Accounted) (key : Key) :
    (s.discover key).2.Accounted := by
  unfold discover
  split <;> try exact h
  split <;> try exact h
  dsimp only
  split
  · exact fail_accounted h _
  by_cases unavailable : (match (Kind.ofStream s.config.server key.stream).direction with
      | .bidi => s.publishedPeerBidi | .uni => s.publishedPeerUni) ≤ key.stream / 4
  · simp only [ite_eq_left unavailable]
    exact fail_accounted h _
  simp only [ite_eq_right unavailable]
  cases grown : (s.tables.get (Kind.ofStream s.config.server key.stream)).grow
      (key.stream / 4) (s.freshRow (Kind.ofStream s.config.server key.stream)) with
  | none => exact fail_accounted h _
  | some table =>
    simp only
    have next := grow_accounted h _ _ grown
    cases located : ({ s with tables := s.tables.put (Kind.ofStream s.config.server key.stream) table } : State).locate key with
    | none => exact next
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      exact putRow_accounted next located { row with active := true } rfl rfl rfl rfl

theorem receiveCall_accounted {s : State} (h : s.Accounted) (key : Key)
    (operation : Row.ReceiveOperation) : (s.receiveCall key operation).2.Accounted := by
  unfold receiveCall
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split <;> try exact h
    split <;> try exact h
    split <;> try exact h
    cases consumed : s.receiving.consume ((row.receiveCall operation).2.receive.released - row.receive.released) with
    | none => exact h
    | some receiving =>
      obtain ⟨ordinal, found⟩ := locate_found located
      have changed := ReceiveAccount.consume_exact _ consumed
      have fixed := row.receiveCall_used operation
      have monotone := row.receiveCall_released operation
      apply replace_accounted h kind index (ordinal, row) (row.receiveCall operation).2 found receiving s.sending
      · dsimp only
        rw [changed.1, fixed]
      · dsimp only
        rw [changed.2]
        omega
      · rfl
      · rfl

theorem grant_accounted {s : State} (h : s.Accounted) (key : Key) :
    (s.grant key).2.Accounted := by
  unfold grant
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    cases pending : row.pendingReserve with
    | none => exact h
    | some amount =>
      simp only
      split <;> try exact h
      obtain ⟨ordinal, found⟩ := locate_found located
      have actual := Sending.reserve_accounted (located_compatible h located) amount
      apply replace_accounted h kind index (ordinal, row)
        { row with send := (row.send.reserve s.sending amount).stream, pendingReserve := none }
        found s.receiving (row.send.reserve s.sending amount).connection
      · rfl
      · rfl
      · exact actual.2.2
      · exact actual.2.1

theorem sendCall_accounted {s : State} (h : s.Accounted) (key : Key) (operation : SendOperation) :
    (s.sendCall key operation).2.Accounted := by
  unfold sendCall
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split <;> try exact h
    split <;> try exact h
    by_cases blocked : ((s.closed.isSome || row.sendEnded) &&
        (match operation with | .pullGrant | .write _ _ | .commit _ => true | _ => false)) = true
    · simp only [ite_eq_left blocked]
      exact h
    simp only [ite_eq_right blocked]
    obtain ⟨ordinal, found⟩ := locate_found located
    have actual := operation.accounted row.send s.sending (located_compatible h located)
    apply replace_accounted h kind index (ordinal, row)
      { row with send := (Sending.call ⟨row.send, s.sending⟩ operation.action).2.stream }
      found s.receiving (Sending.call ⟨row.send, s.sending⟩ operation.action).2.connection
    · rfl
    · rfl
    · exact actual.1
    · exact actual.2

theorem finishSend_accounted {s : State} (h : s.Accounted) (key : Key) (cause : EndCause) :
    (s.finishSend key cause).2.Accounted := by
  unfold finishSend
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split <;> try exact h
    obtain ⟨ordinal, found⟩ := locate_found located
    cases cause with
    | finished =>
      simp only
      split <;> try exact h
      by_cases blocked : (row.pendingReserve.isSome ||
          (match row.send.slot with | .idle => false | _ => true)) = true
      · simp only [ite_eq_left blocked]
        exact h
      simp only [ite_eq_right blocked]
      exact replace_accounted h kind index (ordinal, row) _ found s.receiving s.sending rfl rfl rfl rfl
    | reset code =>
      simp only
      split <;> try exact h
      split <;> try exact h
      have actual := Sending.close_accounted (located_compatible h located)
      apply replace_accounted h kind index (ordinal, row) _ found s.receiving (row.send.close s.sending).connection
      · rfl
      · rfl
      · exact actual.2.2
      · exact actual.2.1

theorem peerStop_accounted {s : State} (h : s.Accounted) (key : Key) (code : Nat) :
    (s.peerStop key code).2.Accounted := by
  unfold peerStop
  split <;> try exact h
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact fail_accounted h _
    split <;> try exact h
    obtain ⟨ordinal, found⟩ := locate_found located
    have actual := Sending.close_accounted (located_compatible h located)
    apply replace_accounted h kind index (ordinal, row) _ found s.receiving (row.send.close s.sending).connection
    · rfl
    · rfl
    · exact actual.2.2
    · exact actual.2.1

theorem cleanup_accounted {s : State} (h : s.Accounted) (key : Key) :
    (s.cleanup key).2.Accounted := by
  unfold cleanup
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    obtain ⟨ordinal, found⟩ := locate_found located
    have actual := Sending.close_accounted (located_compatible h located)
    apply replace_accounted h kind index (ordinal, row) _ found s.receiving (row.send.close s.sending).connection
    · simp only [Receiving.close, Receiving.cancelRead]
      split <;> rfl
    · simp only [Receiving.close, Receiving.cancelRead]
      split <;> rfl
    · exact actual.2.2
    · exact actual.2.1

theorem receiveData_accounted {s : State} (h : s.Accounted) (key : Key)
    (segment : ByteStream.OffsetData UInt8) : (s.receiveData key segment).2.Accounted := by
  unfold receiveData
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact fail_accounted h _
    split
    · exact fail_accounted h _
    split
    · exact fail_accounted h _
    cases stored : row.store segment with
    | none => exact fail_accounted h _
    | some next =>
      cases charged : s.receiving.charge row.receive.credit.used segment.stop with
      | none => exact fail_accounted h _
      | some receiving =>
        obtain ⟨ordinal, found⟩ := locate_found located
        have changed := ReceiveAccount.charge_exact _ _ charged
        have counts := Row.store_counts segment stored
        apply replace_accounted h kind index (ordinal, row) next found receiving s.sending
        · dsimp only
          rw [changed.1, counts.1]
          omega
        · dsimp only
          rw [changed.2.2, counts.2.1]
        · dsimp only
          rw [counts.2.2]
        · dsimp only
          rw [counts.2.2]

theorem receiveEnd_accounted {s : State} (h : s.Accounted) (key : Key)
    (ending : StreamEnd) : (s.receiveEnd key ending).2.Accounted := by
  unfold receiveEnd
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact fail_accounted h _
    split
    · exact fail_accounted h _
    split
    · exact fail_accounted h _
    cases ended : row.endReceive ending with
    | none => exact fail_accounted h _
    | some next =>
      cases charged : s.receiving.charge row.receive.credit.used ending.finalSize with
      | none => exact fail_accounted h _
      | some receiving =>
        obtain ⟨ordinal, found⟩ := locate_found located
        have changed := ReceiveAccount.charge_exact _ _ charged
        have counts := Row.endReceive_counts ending ended
        apply replace_accounted h kind index (ordinal, row) next found receiving s.sending
        · dsimp only
          rw [changed.1, counts.2.1]
          omega
        · dsimp only
          rw [changed.2.2, counts.2.2.1]
        · dsimp only
          rw [counts.2.2.2]
        · dsimp only
          rw [counts.2.2.2]

theorem pullEnd_accounted {s : State} (h : s.Accounted) (key : Key) :
    (s.pullEnd key).2.Accounted := by
  unfold pullEnd
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact h
    · obtain ⟨ordinal, found⟩ := locate_found located
      have counts := row.pullEnd_counts
      apply replace_accounted h kind index (ordinal, row) row.pullEnd.2 found s.receiving s.sending
      · dsimp only
        rw [counts.1]
      · dsimp only
        rw [counts.2.1]
      · dsimp only
        rw [counts.2.2]
      · dsimp only
        rw [counts.2.2]

theorem retire_accounted {s : State} (h : s.Accounted)
    (rows : ∀ kind row, row ∈ (s.tables.get kind).rows → row.2.Bounded)
    (key : Key) : (s.retire key).2.Accounted := by
  unfold retire
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split <;> try exact h
    rename_i ready
    obtain ⟨ordinal, found⟩ := locate_found located
    have bounded := rows kind (ordinal, row) (List.mem_of_getElem? found)
    have released := bounded.1.2.2.2.2.2.2.2.1
    have before := bounded.2.1.1
    have unreserved : row.send.reserved = 0 := by
      cases slot : row.send.slot <;>
        simp [Row.retirable, Row.cleaned, slot, Sending.reserved] at ready ⊢
    cases consumed : s.receiving.consume (row.receive.credit.used - row.receive.released) with
    | none => exact h
    | some receiving =>
      cases retired : (s.tables.get kind).retire index with
      | none => exact h
      | some table =>
        have counts := ReceiveAccount.consume_exact _ consumed
        have rx := Space.retire_weight index (fun r : Row => r.receive.credit.used) (ordinal, row) found retired
        have used := Space.retire_weight index (fun r : Row => r.receive.released) (ordinal, row) found retired
        have tx := Space.retire_weight index (fun r : Row => r.send.credit.used) (ordinal, row) found retired
        have reserved := Space.retire_weight index (fun r : Row => r.send.reserved) (ordinal, row) found retired
        have allRx := Tables.put_weight s.tables kind table (fun r => r.receive.credit.used)
        have allUsed := Tables.put_weight s.tables kind table (fun r => r.receive.released)
        have allTx := Tables.put_weight s.tables kind table (fun r => r.send.credit.used)
        have allReserved := Tables.put_weight s.tables kind table (fun r => r.send.reserved)
        dsimp only at released before rx used tx reserved
        rcases h with ⟨hrx, hconsumed, htx, hreserved⟩
        constructor <;> dsimp only
        · rw [counts.1]
          omega
        · rw [counts.2]
          omega
        · omega
        · omega

theorem publishConnectionCredit_backed {s : State} (h : s.receiving.Bounded) (maximum : Nat)
    (published : s.publishConnectionCredit.1 = .connectionCredit maximum) :
    maximum ≤ s.receiving.capacity + s.receiving.consumed ∧ maximum < streamBound := by
  unfold publishConnectionCredit at published
  split at published
  · cases published
  dsimp only at published
  split at published
  · cases published
  cases published
  rcases h with ⟨_, nonneg, bound, _, _, backed⟩
  omega

theorem publishStreamCredit_backed {s : State}
    (bounded : ∀ kind row, row ∈ (s.tables.get kind).rows → row.2.Bounded)
    (key : Key) (maximum : Nat)
    (published : (s.publishStreamCredit key).1 = .streamCredit key maximum) :
    ∃ kind index row, s.locate key = some (kind, index, row) ∧
      maximum ≤ row.receive.released + row.receive.window ∧ maximum < streamBound ∧
      row.receiveEnd = none := by
  unfold publishStreamCredit at published
  split at published
  · cases published
  cases located : s.locate key with
  | none => simp only [located] at published; cases published
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only [located] at published
    split at published
    · cases published
    rename_i enabled
    split at published
    · cases published
    cases published
    obtain ⟨ordinal, found⟩ := locate_found located
    have bounds := (bounded kind (ordinal, row) (List.mem_of_getElem? found)).1
    rcases bounds with ⟨_, _, _, _, nonneg, limit, backed, _⟩
    dsimp only at nonneg limit backed
    refine ⟨kind, index, row, rfl, by omega, by omega, ?_⟩
    cases ending : row.receiveEnd with
    | none => rfl
    | some value => simp [ending] at enabled

end State

inductive Action where
  | requestOpen (request : OpenRequest)
  | openCredit (direction : Direction) (maximum : Nat)
  | completeOpen (direction : Direction)
  | pullOpen (direction : Direction)
  | discover (key : Key)
  | pullPeerOpen (key : Key)
  | receiveCall (key : Key) (operation : Row.ReceiveOperation)
  | receiveData (key : Key) (segment : ByteStream.OffsetData UInt8)
  | receiveEnd (key : Key) (ending : StreamEnd)
  | pullEnd (key : Key)
  | reserve (key : Key) (amount : Nat)
  | grant (key : Key)
  | sendCall (key : Key) (operation : State.SendOperation)
  | sendCredit (maximum : Nat)
  | finishSend (key : Key) (cause : EndCause)
  | pullSendEnd (key : Key)
  | stopReceive (key : Key) (code : Nat)
  | pullStop (key : Key)
  | peerStop (key : Key) (code : Nat)
  | pullStopped (key : Key)
  | close (cause : CloseCause)
  | providerClose (cause : CloseCause)
  | pullClose
  | cleanup (key : Key)
  | retire (key : Key)
  | publishStreamCredit (key : Key)
  | publishConnectionCredit
  | publishPeerCredit (direction : Direction)
  deriving DecidableEq, Repr

def call (s : State) : Action → Notice × State
  | .requestOpen request => s.requestOpen request
  | .openCredit direction maximum => s.openCredit direction maximum
  | .completeOpen direction => s.completeOpen direction
  | .pullOpen direction => s.pullOpen direction
  | .discover key => s.discover key
  | .pullPeerOpen key => s.pullPeerOpen key
  | .receiveCall key operation => s.receiveCall key operation
  | .receiveData key segment => s.receiveData key segment
  | .receiveEnd key ending => s.receiveEnd key ending
  | .pullEnd key => s.pullEnd key
  | .reserve key amount => s.reserve key amount
  | .grant key => s.grant key
  | .sendCall key operation => s.sendCall key operation
  | .sendCredit maximum => s.sendCredit maximum
  | .finishSend key cause => s.finishSend key cause
  | .pullSendEnd key => s.pullSendEnd key
  | .stopReceive key code => s.stopReceive key code
  | .pullStop key => s.pullStop key
  | .peerStop key code => s.peerStop key code
  | .pullStopped key => s.pullStopped key
  | .close cause => match cause with
    | .application _ | .localExhaustion | .providerClosed => s.close cause
    | _ => (.answer (.refused .invalid), s)
  | .providerClose cause => s.close cause
  | .pullClose => s.pullClose
  | .cleanup key => s.cleanup key
  | .retire key => s.retire key
  | .publishStreamCredit key => s.publishStreamCredit key
  | .publishConnectionCredit => s.publishConnectionCredit
  | .publishPeerCredit direction => s.publishPeerCredit direction

/-- Connection counters are derived from actual row operations. The row
bounds used by retirement ensure that discarded final-size charge cannot
subtract a lease twice. No resulting-state equality is a step premise. -/
theorem call_accounted {s : State} (h : s.Accounted)
    (rows : ∀ kind row, row ∈ (s.tables.get kind).rows → row.2.Bounded)
    (action : Action) : (call s action).2.Accounted := by
  cases action with
  | completeOpen direction => exact s.completeOpen_accounted h direction
  | pullOpen direction => exact s.pullOpen_accounted h direction
  | discover key => exact s.discover_accounted h key
  | receiveCall key operation => exact s.receiveCall_accounted h key operation
  | receiveData key segment => exact s.receiveData_accounted h key segment
  | receiveEnd key ending => exact s.receiveEnd_accounted h key ending
  | pullEnd key => exact s.pullEnd_accounted h key
  | grant key => exact s.grant_accounted h key
  | sendCall key operation => exact s.sendCall_accounted h key operation
  | finishSend key cause => exact s.finishSend_accounted h key cause
  | peerStop key code => exact s.peerStop_accounted h key code
  | cleanup key => exact s.cleanup_accounted h key
  | retire key => exact s.retire_accounted h rows key
  | requestOpen request => exact ⟨h.receive, h.consumed, h.send, h.reserved⟩
  | openCredit direction maximum => exact ⟨h.receive, h.consumed, h.send, h.reserved⟩
  | sendCredit maximum =>
    simp only [call, State.sendCredit]
    split <;> exact ⟨h.receive, h.consumed, h.send, h.reserved⟩
  | providerClose cause =>
    simp only [call, State.close]
    by_cases invalid : (match cause with
      | .application code | .transport code => decide (streamBound ≤ code)
      | .tls alert => decide (256 ≤ alert) | _ => false) = true
    · simp only [ite_eq_left invalid]; exact h
    simp only [ite_eq_right invalid]
    split <;> exact ⟨h.receive, h.consumed, h.send, h.reserved⟩
  | close cause =>
    cases cause <;> simp only [call, State.close] <;>
      repeat first | exact ⟨h.receive, h.consumed, h.send, h.reserved⟩ | split
  | pullClose =>
    simp only [call, State.pullClose]
    split <;> try exact h
    split <;> exact ⟨h.receive, h.consumed, h.send, h.reserved⟩
  | publishConnectionCredit =>
    simp only [call, State.publishConnectionCredit]
    split <;> try exact h
    split <;> exact ⟨h.receive, h.consumed, h.send, h.reserved⟩
  | publishPeerCredit direction =>
    simp only [call, State.publishPeerCredit]
    split <;> try exact h
    cases direction <;> simp only <;> split <;> exact ⟨h.receive, h.consumed, h.send, h.reserved⟩
  | pullPeerOpen key =>
    simp only [call, State.pullPeerOpen]
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      exact State.putRow_accounted h located _ rfl rfl rfl rfl
  | reserve key amount =>
    simp only [call, State.reserve]
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      split <;> try exact h
      split <;> try exact h
      split <;> try exact h
      split <;> try exact h
      by_cases occupied : (row.pendingReserve.isSome ||
          (match row.send.slot with | .idle => false | _ => true)) = true
      · simp only [ite_eq_left occupied]; exact h
      simp only [ite_eq_right occupied]
      exact State.putRow_accounted h located _ rfl rfl rfl rfl
  | pullSendEnd key =>
    simp only [call, State.pullSendEnd]
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      exact State.putRow_accounted h located _ rfl rfl rfl rfl
  | pullStop key =>
    simp only [call, State.pullStop]
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      exact State.putRow_accounted h located _ rfl rfl rfl rfl
  | pullStopped key =>
    simp only [call, State.pullStopped]
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      split <;> try exact h
      exact State.putRow_accounted h located _ rfl rfl rfl rfl
  | stopReceive key code =>
    simp only [call, State.stopReceive]
    split <;> try exact h
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      split <;> try exact h
      apply State.putRow_accounted h located _
      · simp only [Receiving.cancelRead]; split <;> rfl
      · simp only [Receiving.cancelRead]; split <;> rfl
      · rfl
      · rfl
  | publishStreamCredit key =>
    simp only [call, State.publishStreamCredit]
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      split <;> try exact h
      exact State.putRow_accounted h located _ rfl rfl rfl rfl

theorem call_sized {s : State} (h : s.Sized) (action : Action) : (call s action).2.Sized := by
  cases action with
  | completeOpen direction =>
    simp only [call, State.completeOpen]
    split <;> try exact h
    split
    · split <;> try exact h
      split <;> try exact h
      rename_i table grown
      exact State.grow_sized h _ _ grown
    · exact h
  | discover key =>
    simp only [call, State.discover]
    split <;> try exact h
    split <;> try exact h
    split
    · exact State.fail_sized h _
    by_cases unavailable : (match (Kind.ofStream s.config.server key.stream).direction with
        | .bidi => s.publishedPeerBidi | .uni => s.publishedPeerUni) ≤ key.stream / 4
    · simp only [ite_eq_left unavailable]
      exact State.fail_sized h _
    simp only [ite_eq_right unavailable]
    cases grown : (s.tables.get (Kind.ofStream s.config.server key.stream)).grow
        (key.stream / 4) (s.freshRow (Kind.ofStream s.config.server key.stream)) with
    | none => exact State.fail_sized h _
    | some table =>
      simp only
      have next := State.grow_sized h _ _ grown
      split
      · exact next
      · exact State.putRow_sized next _ _ _
  | retire key =>
    simp only [call, State.retire]
    split <;> try exact h
    split <;> try exact h
    split <;> try exact h
    rename_i receiving table consumed retired
    apply Tables.put_each s.tables _ _
      (fun k table => table.Bounded ∧ table.Names ∧ table.capacity = State.configuredCapacity s.config k) h
    exact ⟨Space.retire_bounded (h _).1 _ retired, Space.retire_names (h _).2.1 _ retired,
      (Space.retire_capacity retired).trans (h _).2.2⟩
  | _ =>
    simp only [call, State.requestOpen, State.openCredit, State.pullOpen, State.pullPeerOpen,
      State.receiveCall, State.receiveData, State.receiveEnd, State.pullEnd, State.reserve,
      State.grant, State.sendCall, State.sendCredit, State.finishSend, State.pullSendEnd,
      State.stopReceive, State.pullStop, State.peerStop, State.pullStopped, State.close,
      State.pullClose, State.cleanup, State.publishStreamCredit, State.publishConnectionCredit,
      State.publishPeerCredit]
    all_goals repeat first
      | split
      | exact h
      | exact State.putRow_sized h _ _ _
      | exact State.fail_sized h _

theorem call_resources {s : State} (h : s.Resources) (accounted : s.Accounted)
    (action : Action) : (call s action).2.Resources := by
  cases action with
  | completeOpen direction => exact s.completeOpen_resources h direction
  | pullOpen direction => exact s.pullOpen_resources h direction
  | discover key => exact s.discover_resources h key
  | receiveCall key operation => exact s.receiveCall_resources h key operation
  | receiveData key segment => exact s.receiveData_resources h key segment
  | receiveEnd key ending => exact s.receiveEnd_resources h key ending
  | pullEnd key => exact s.pullEnd_resources h key
  | grant key => exact s.grant_resources h accounted key
  | sendCall key operation => exact s.sendCall_resources h accounted key operation
  | finishSend key cause => exact s.finishSend_resources h accounted key cause
  | peerStop key code => exact s.peerStop_resources h accounted key code
  | cleanup key => exact s.cleanup_resources h accounted key
  | retire key => exact s.retire_resources h key
  | requestOpen request => exact ⟨h.rows, h.receiving, h.sending⟩
  | openCredit direction maximum => exact ⟨h.rows, h.receiving, h.sending⟩
  | sendCredit maximum =>
    simp only [call, State.sendCredit]
    split
    · exact h
    · exact ⟨h.rows, h.receiving, SendCredit.raise_bounded h.sending maximum⟩
  | providerClose cause =>
    simp only [call, State.close]
    by_cases invalid : (match cause with
      | .application code | .transport code => decide (streamBound ≤ code)
      | .tls alert => decide (256 ≤ alert) | _ => false) = true
    · simp only [ite_eq_left invalid]; exact h
    simp only [ite_eq_right invalid]
    split <;> exact ⟨h.rows, h.receiving, h.sending⟩
  | close cause =>
    cases cause <;> simp only [call, State.close] <;>
      repeat first | exact ⟨h.rows, h.receiving, h.sending⟩ | split
  | pullClose =>
    simp only [call, State.pullClose]
    split <;> try exact h
    split <;> exact ⟨h.rows, h.receiving, h.sending⟩
  | publishConnectionCredit =>
    simp only [call, State.publishConnectionCredit]
    split <;> try exact h
    split <;> exact ⟨h.rows, h.receiving, h.sending⟩
  | publishPeerCredit direction =>
    simp only [call, State.publishPeerCredit]
    split <;> try exact h
    cases direction <;> simp only <;> split <;> exact ⟨h.rows, h.receiving, h.sending⟩
  | pullPeerOpen key =>
    simp only [call, State.pullPeerOpen]
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      apply State.replace_resources h kind index _ _ s.receiving s.sending h.receiving h.sending
      exact State.located_bounded (row := row) h.rows located
  | reserve key amount =>
    simp only [call, State.reserve]
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      split <;> try exact h
      split <;> try exact h
      split <;> try exact h
      rename_i fits
      split <;> try exact h
      by_cases occupied : (row.pendingReserve.isSome ||
          (match row.send.slot with | .idle => false | _ => true)) = true
      · simp only [ite_eq_left occupied]; exact h
      simp only [ite_eq_right occupied]
      have bounded := State.located_bounded h.rows located
      apply State.replace_resources h kind index _ _ s.receiving s.sending h.receiving h.sending
      refine ⟨bounded.1, bounded.2.1, bounded.2.2.1, bounded.2.2.2.1, ?_,
        bounded.2.2.2.2.2.1, bounded.2.2.2.2.2.2⟩
      intro actual pending
      cases pending
      dsimp only
      exact ⟨by omega, by omega⟩
  | pullSendEnd key =>
    simp only [call, State.pullSendEnd]
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      apply State.replace_resources h kind index _ _ s.receiving s.sending h.receiving h.sending
      exact State.located_bounded (row := row) h.rows located
  | pullStop key =>
    simp only [call, State.pullStop]
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      apply State.replace_resources h kind index _ _ s.receiving s.sending h.receiving h.sending
      exact State.located_bounded (row := row) h.rows located
  | pullStopped key =>
    simp only [call, State.pullStopped]
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      split <;> try exact h
      apply State.replace_resources h kind index _ _ s.receiving s.sending h.receiving h.sending
      exact State.located_bounded (row := row) h.rows located
  | stopReceive key code =>
    simp only [call, State.stopReceive]
    split <;> try exact h
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      split <;> try exact h
      apply State.replace_resources h kind index _ _ s.receiving s.sending h.receiving h.sending
      exact Row.cancelReceive_bounded (State.located_bounded h.rows located)
  | publishStreamCredit key =>
    simp only [call, State.publishStreamCredit]
    split <;> try exact h
    cases located : s.locate key with
    | none => exact h
    | some locatedRow =>
      rcases locatedRow with ⟨kind, index, row⟩
      simp only
      split <;> try exact h
      split <;> try exact h
      apply State.replace_resources h kind index _ _ s.receiving s.sending h.receiving h.sending
      exact State.located_bounded (row := row) h.rows located

theorem call_opening {s : State} (h : s.opening.Bounded) (action : Action) :
    (call s action).2.opening.Bounded := by
  cases action with
  | requestOpen request => exact OpeningPair.call_bounded h (.request request)
  | openCredit direction maximum => exact OpeningPair.call_bounded h (.credit direction maximum)
  | completeOpen direction =>
    simp only [call, State.completeOpen]
    split <;> try exact h
    split
    · split <;> try exact h
      split <;> try exact h
      exact OpeningPair.routed_bounded h direction .complete
    · exact OpeningPair.routed_bounded h direction .complete
  | pullOpen direction =>
    simp only [call, State.pullOpen]
    split
    · split
      · exact h
      · exact OpeningPair.routed_bounded h direction .take
    · exact OpeningPair.routed_bounded h direction .take
  | _ =>
    simp only [call, State.discover, State.pullPeerOpen,
      State.receiveCall, State.receiveData, State.receiveEnd, State.pullEnd, State.reserve,
      State.grant, State.sendCall, State.sendCredit, State.finishSend, State.pullSendEnd,
      State.stopReceive, State.pullStop, State.peerStop, State.pullStopped, State.close,
      State.pullClose, State.cleanup, State.retire, State.publishStreamCredit,
      State.publishConnectionCredit, State.publishPeerCredit, State.fail]
    all_goals repeat first
      | split
      | exact h
      | exact OpeningPair.call_bounded h .close

theorem call_epoch (state : State) (action : Action) : (call state action).2.epoch = state.epoch := by
  cases action <;>
    simp only [call, State.requestOpen, State.openCredit, State.completeOpen, State.pullOpen,
      State.discover, State.pullPeerOpen, State.receiveCall, State.receiveData, State.receiveEnd,
      State.pullEnd, State.reserve, State.grant, State.sendCall, State.sendCredit, State.finishSend,
      State.pullSendEnd, State.stopReceive, State.pullStop, State.peerStop, State.pullStopped,
      State.close, State.pullClose, State.cleanup, State.retire, State.publishStreamCredit,
      State.publishConnectionCredit, State.publishPeerCredit, State.fail]
  all_goals repeat first | split | rfl

inductive Port where
  | aboveInput | belowInput | aboveOutput | belowOutput | internal
  deriving DecidableEq, Repr

/-- The directions are part of the service contract. In particular, an
above caller cannot manufacture TLS or transport-close provenance. Internal
grant/delivery work does not pretend to consume another Source item. -/
def Action.port : Action → Port
  | .requestOpen _ | .reserve _ _ | .finishSend _ _ | .stopReceive _ _ |
    .retire _ | .close _ => .aboveInput
  | .openCredit _ _ | .discover _ | .receiveData _ _ | .receiveEnd _ _ |
    .sendCredit _ | .peerStop _ _ | .providerClose _ => .belowInput
  | .pullOpen _ | .pullPeerOpen _ | .pullEnd _ | .pullStopped _ | .pullClose => .aboveOutput
  | .pullSendEnd _ | .pullStop _ | .publishStreamCredit _ |
    .publishConnectionCredit | .publishPeerCredit _ => .belowOutput
  | .completeOpen _ | .grant _ | .cleanup _ => .internal
  | .receiveCall _ operation => match operation with
    | .read _ | .release _ | .cancelRead => .aboveInput
    | .pull => .aboveOutput
    | .deliver => .internal
  | .sendCall _ operation => match operation with
    | .write _ _ | .commit _ => .aboveInput
    | .pullGrant => .aboveOutput
    | .pullData => .belowOutput
    | .release _ | .credit _ => .belowInput

/-- One actual service operation, including output transfers. Causality is
computed by the operation; no constructor assumes the resulting invariant. -/
inductive BoundaryStep : State → Action → Notice → State → Prop where
  | called {before action notice after} (observed : call before action = (notice, after)) :
      BoundaryStep before action notice after

inductive Run : State → List (Action × Notice) → State → Prop where
  | nil (state) : Run state [] state
  | cons {before action notice next rest after}
      (step : BoundaryStep before action notice next) (later : Run next rest after) :
      Run before ((action, notice) :: rest) after

def execute (state : State) : List Action → State
  | [] => state
  | action :: rest => execute (call state action).2 rest

theorem execute_resources {state : State} (resources : state.Resources) (accounted : state.Accounted)
    (actions : List Action) : (execute state actions).Resources ∧ (execute state actions).Accounted := by
  induction actions generalizing state with
  | nil => exact ⟨resources, accounted⟩
  | cons action rest ih =>
    exact ih (call_resources resources accounted action) (call_accounted accounted resources.rows action)

/-- For every actual caller schedule, live rows and cumulative retired
charge have the same connection totals. Receive release and reset retirement
renew capacity; merely delivering or pulling a data notice does not. -/
theorem every_schedule_resources (config : Configuration) (actions : List Action) :
    (execute (.initial config) actions).Resources ∧ (execute (.initial config) actions).Accounted :=
  execute_resources (State.initial_resources config) (State.initial_accounted config) actions

theorem execute_sized {state : State} (sized : state.Sized) (actions : List Action) :
    (execute state actions).Sized := by
  induction actions generalizing state with
  | nil => exact sized
  | cons action rest ih => exact ih (call_sized sized action)

theorem every_schedule_sized (config : Configuration) (actions : List Action) :
    (execute (.initial config) actions).Sized := execute_sized (State.initial_sized config) actions

theorem execute_opening {state : State} (bounded : state.opening.Bounded) (actions : List Action) :
    (execute state actions).opening.Bounded := by
  induction actions generalizing state with
  | nil => exact bounded
  | cons action rest ih => exact ih (call_opening bounded action)

theorem execute_epoch (state : State) (actions : List Action) : (execute state actions).epoch = state.epoch := by
  induction actions generalizing state with
  | nil => rfl
  | cons action rest ih => exact (ih _).trans (call_epoch state action)

/-- Retired totals use fixed wire-sized counters, even when a connection
has created and retired many streams. No list of retired streams is retained. -/
theorem retired_counters {state : State} (resources : state.Resources) (accounted : state.Accounted) :
    state.retiredReceived < streamBound ∧ state.retiredConsumed < streamBound ∧
    state.retiredSent < streamBound := by
  have received := accounted.receive
  have consumed := accounted.consumed
  have sent := accounted.send
  rcases resources.receiving with ⟨_, _, bound, used, returned, _⟩
  rcases resources.sending with ⟨_, sendBound, sendUsed⟩
  omega

/-- Every advertised stream slot is backed by a live-table position, even
before the peer starts that stream. Merely growing a numeric MAX_STREAMS
value cannot bypass the configured number of rows. -/
theorem live_and_future_rows {state : State} (sized : state.Sized) (kind : Kind) :
    (state.tables.get kind).rows.length +
      Implicit.size (state.tables.get kind).implicit +
      ((state.tables.get kind).limit - (state.tables.get kind).next) ≤
      State.configuredCapacity state.config kind := by
  rw [← (sized kind).2.2]
  exact Space.admitted_liability (sized kind).1

theorem live_and_interval_storage {state : State} (sized : state.Sized) (kind : Kind) :
    (state.tables.get kind).rows.length + (state.tables.get kind).implicit.length +
      ((state.tables.get kind).limit - (state.tables.get kind).next) ≤
      State.configuredCapacity state.config kind := by
  rw [← (sized kind).2.2]
  exact Space.sparse_storage (sized kind).1 (sized kind).2.1

def observations (state : State) : List Action → List (Action × Notice)
  | [] => []
  | action :: rest => (action, (call state action).1) :: observations (call state action).2 rest

theorem actual_run (state : State) (actions : List Action) :
    Run state (observations state actions) (execute state actions) := by
  induction actions generalizing state with
  | nil => exact .nil _
  | cons action rest ih => exact .cons (.called rfl) (ih _)

structure Implementation (σ : Type) where
  initial : Configuration → σ
  call : σ → Action → Notice × σ
  view : σ → State

structure Obligations {σ : Type} (provider : Implementation σ) : Prop where
  initial : ∀ config, provider.view (provider.initial config) = State.initial config
  call : ∀ state action,
    let expected := call (provider.view state) action
    let actual := provider.call state action
    actual.1 = expected.1 ∧ provider.view actual.2 = expected.2

def reference : Implementation State := ⟨State.initial, call, id⟩

theorem reference_meets : Obligations reference := ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

namespace Examples

def config : Configuration := ⟨false, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4⟩
def key : Key := ⟨0, 0⟩
def sendToken : Token := ⟨key, .send, 0⟩
def receiveToken : Token := ⟨key, .receive, 0⟩

def opened : State := execute (.initial config)
  [.requestOpen ⟨0, 3, .bidi⟩, .openCredit .bidi 1, .completeOpen .bidi, .pullOpen .bidi]

example : (opened.locate key).map (fun (_, _, row) => row.announced) = some true := by decide
example : ((State.initial config).pullOpen .bidi).1 = .opening (.taken none) := by decide
example : (opened.reserve key 5).1 = .answer (.refused .invalid) := by decide
example : (opened.sendCall key (.write sendToken [1])).1 = .send (.answer (.refused .occupied)) := by decide

def exchanged : State := execute opened
  [.reserve key 3, .grant key, .sendCall key .pullGrant,
   .sendCall key (.write sendToken [1, 2]), .sendCall key (.commit sendToken),
   .sendCall key .pullData,
   .receiveData key ⟨1, [8]⟩, .receiveData key ⟨0, [9]⟩,
   .receiveEnd key ⟨2, .finished⟩,
   .receiveCall key (.read 4), .receiveCall key .deliver, .receiveCall key .pull]

/-- Delivery does not renew connection credit; FIN is available while the
last receive lease is still held by the consumer. -/
example : exchanged.receiving.credit.used = 2 ∧ exchanged.receiving.credit.limit = 4 ∧
    exchanged.receiving.consumed = 0 ∧
    (exchanged.pullEnd key).1 = .ended key ⟨2, .finished⟩ := by decide

def retired : State := execute exchanged
  [.pullEnd key, .receiveCall key (.release receiveToken),
   .sendCall key (.release sendToken), .finishSend key .finished,
   .pullSendEnd key, .retire key]

example : retired.locate key = none ∧ retired.retiredReceived = 2 ∧
    retired.receiving.credit.used = 2 ∧ retired.receiving.consumed = 2 ∧
    retired.receiving.credit.limit = 6 ∧ retired.tables.localBidi.next = 1 ∧
    retired.tables.localBidi.retired = 1 := by decide

example : (exchanged.receiveEnd key ⟨3, .finished⟩).1 = .answer (.protocol (.transport 6)) := by decide
example : (exchanged.receiveData key ⟨2, [3]⟩).1 = .answer (.protocol (.transport 6)) := by decide
example : (exchanged.retire key).1 = .answer .blocked := by decide

def closed : State := (exchanged.close (.application 0x100)).2
example : (closed.receiveCall key (.read 1)).1 = .answer (.refused .closed) ∧
    (closed.sendCall key (.write sendToken [3])).1 = .answer (.refused .closed) ∧
    (closed.receiveCall key (.release receiveToken)).1 = .receive (.answer .accepted) := by decide

def renewed : State := execute opened
  [.receiveData key ⟨0, [9, 8]⟩, .receiveCall key (.read 2),
   .receiveCall key .deliver, .receiveCall key .pull, .receiveCall key (.release receiveToken)]

example : renewed.receiving.credit.limit = 6 ∧ renewed.publishedConnection = 4 ∧
    (renewed.receiveData key ⟨4, [7]⟩).1 = .answer (.protocol (.transport 3)) := by decide

def advertised : State := execute renewed [.publishStreamCredit key, .publishConnectionCredit]
example : advertised.publishedConnection = 6 ∧
    (advertised.receiveData key ⟨4, [7]⟩).1 = .answer .accepted := by decide

/-- A known final size suppresses further stream-credit publication, even
when release replenished the generic account internally. -/
example : ((exchanged.receiveCall key (.release receiveToken)).2.publishStreamCredit key).1 =
    .answer .quiet := by decide

def retiredPeer : State := execute (.initial config)
  [.discover ⟨0, 3⟩, .pullPeerOpen ⟨0, 3⟩, .receiveEnd ⟨0, 3⟩ ⟨0, .finished⟩,
   .pullEnd ⟨0, 3⟩, .retire ⟨0, 3⟩]
example : retiredPeer.tables.peerUni.limit = 2 ∧ retiredPeer.publishedPeerUni = 1 ∧
    (retiredPeer.discover ⟨0, 7⟩).1 = .answer (.protocol (.transport 4)) ∧
    ((retiredPeer.publishPeerCredit .uni).2.discover ⟨0, 7⟩).1 = .answer .accepted := by decide

def unread : State := execute opened
  [.receiveData key ⟨0, [9, 8]⟩, .receiveCall key (.read 2), .receiveCall key .deliver,
   .close (.application 0x100)]
example : (unread.receiveCall key .pull).1 = .discardReceive ⟨receiveToken, 0, [9, 8]⟩ ∧
    (unread.finishSend key (.reset 1)).1 = .answer (.refused .closed) ∧
    (unread.stopReceive key 1).1 = .answer (.refused .closed) ∧
    (unread.peerStop key 1).1 = .answer (.refused .closed) ∧
    (unread.pullSendEnd key).1 = .answer .quiet ∧
    (unread.pullStop key).1 = .answer .quiet := by decide

example : (call opened (.close (.tls 42))).1 = .answer (.refused .invalid) ∧
    (call opened (.providerClose (.tls 42))).1 = .answer .accepted := by decide

/-- An empty FIN completes a pending read without leaving a private read
slot behind. It neither fabricates a data chunk nor steals an exposed lease. -/
def emptyEnd : State := execute opened
  [.receiveCall key (.read 4), .receiveEnd key ⟨0, .finished⟩, .pullEnd key]

example : (emptyEnd.locate key).map (fun (_, _, row) => row.receive.slot) = some .idle ∧
    (emptyEnd.receiveCall key .pull).1 = .receive (.data none) := by decide

def secondKey : Key := ⟨0, 4⟩
def competing : State := execute (.initial { config with localBidi := 2 })
  [.openCredit .bidi 2,
   .requestOpen ⟨0, 3, .bidi⟩, .completeOpen .bidi, .pullOpen .bidi,
   .requestOpen ⟨0, 4, .bidi⟩, .completeOpen .bidi, .pullOpen .bidi,
   .reserve key 3, .grant key, .sendCall key .pullGrant,
   .reserve secondKey 2]

/-- Per-stream admission does not promise connection credit twice. A
pending request stays in its own row while another stream commits its span. -/
example : (competing.grant secondKey).1 = .answer .quiet ∧
    competing.sending.reserved = 3 ∧
    (competing.locate secondKey).map (fun (_, _, row) => row.pendingReserve) = some (some 2) := by decide

def available : State := execute competing
  [.sendCall key (.write sendToken [1, 2]), .sendCall key (.commit sendToken), .grant secondKey]

example : available.sending.credit.used = 2 ∧ available.sending.reserved = 2 ∧
    (available.sendCall secondKey .pullGrant).1 =
      .send (.grant (some ⟨⟨secondKey, .send, 0⟩, 2⟩)) := by decide

end Examples

#print axioms every_schedule_resources
#print axioms every_schedule_sized
#print axioms retired_counters
#print axioms live_and_future_rows
#print axioms execute_opening
#print axioms execute_epoch
#print axioms State.publishConnectionCredit_backed
#print axioms State.publishStreamCredit_backed
#print axioms actual_run
#print axioms reference_meets

end Boundary
end Http3Stream
