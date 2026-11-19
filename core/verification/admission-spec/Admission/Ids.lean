module

public import Admission.Erase

@[expose] public section

/-!
# Identifiers

Two small kernels for the identifiers a protocol hands out. They are kept
apart because they mean different things.

**A monotone mark** (`Unused`, `advance`). The mark `next` is the first
identifier never used: every identifier below it was used or skipped, and
only an identifier at or above it is new. Using an identifier advances the
mark past it. Advancing never makes an old identifier new again
(`not_unused_of_le`), so a stale reference cannot name a later record, and
erasing a record leaves the mark where it was, so its identifier stays used
without a tombstone (`Below`, `Below.eraseWhere`, `Below.eraseKey`). A limit
on the identifiers the representation or the peer allows is an exhaustion
bound: once the mark reaches it, nothing below it is new (`not_unused_of_limit`),
and advancing never wraps back under it (`limit_le_advance`).

**A free identifier among current reservations** (`firstFree`). Among at
most `n` reserved identifiers, a search of the `n + 1` candidates `0 .. n`
finds one that is not reserved (`firstFree_some`), the least such
(`firstFree_least`). Identifiers are reused once their reservation ends.

What stays with each protocol: its namespace classes (initiator and
direction bits), its wire bounds, how the mark is stored (HTTP/2 keeps the
largest identifier used, so its mark is that plus one), what happens to the
identifiers an advance skips (HTTP/2 treats them as closed, RFC 9113 section
5.1.1; QUIC opens them, RFC 9000 sections 2.1 and 3.2), and cumulative
limits that erasure must not refund (QUIC MAX_STREAMS, RFC 9000 section 4.6).
Neither kernel is an allocator for identifiers that must be unpredictable
(DNS, RFC 5452 section 9.2) or that become reusable after a lifetime (IPv4
Identification, RFC 6864 section 4.3).
-/

namespace Admission

/-! ## A monotone mark -/

/-- `id` is new under the mark `next`: no identifier at or above the mark has
been used. -/
def Unused (next id : Nat) : Prop := next ≤ id

instance (next id : Nat) : Decidable (Unused next id) :=
  inferInstanceAs (Decidable (next ≤ id))

/-- The mark after `id` is used. -/
def advance (next id : Nat) : Nat := max next (id + 1)

theorem unused_iff {next id : Nat} : Unused next id ↔ next ≤ id := Iff.rfl

theorem advance_eq (next id : Nat) : advance next id = max next (id + 1) := rfl

/-- The mark never moves back. -/
theorem le_advance (next id : Nat) : next ≤ advance next id := Nat.le_max_left _ _

/-- The identifier just used is below the advanced mark. -/
theorem lt_advance (next id : Nat) : id < advance next id :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self id) (Nat.le_max_right _ _)

/-- The identifier just used is no longer new. -/
theorem not_unused_advance (next id : Nat) : ¬ Unused (advance next id) id :=
  Nat.not_le.mpr (lt_advance next id)

/-- Using a new identifier moves the mark to just past it. -/
theorem advance_of_unused {next id : Nat} (fresh : Unused next id) :
    advance next id = id + 1 := by
  simp only [advance, unused_iff] at *
  omega

/-- Using an identifier already below the mark leaves the mark. -/
theorem advance_of_lt {next id : Nat} (used : id < next) : advance next id = next := by
  simp only [advance]
  omega

/-- Advancing the mark never makes an old identifier new: an identifier new
under a later mark was new under every earlier one. -/
theorem unused_of_le {next later id : Nat} (mono : next ≤ later) (fresh : Unused later id) :
    Unused next id :=
  Nat.le_trans mono fresh

/-- The same, read forwards: an identifier that is not new stays not new. -/
theorem not_unused_of_le {next later id : Nat} (mono : next ≤ later) (used : ¬ Unused next id) :
    ¬ Unused later id :=
  fun fresh => used (unused_of_le mono fresh)

/-- What is new after an advance: what was new before, above the identifier
used. -/
theorem unused_advance_iff {next used id : Nat} :
    Unused (advance next used) id ↔ Unused next id ∧ used < id := by
  simp only [advance, unused_iff]
  omega

/-- Advances commute and each one only raises the mark. -/
theorem advance_advance (next i j : Nat) :
    advance (advance next i) j = advance (advance next j) i := by
  simp only [advance]
  omega

/-! ### Exhaustion -/

/-- Once the mark reaches a limit, no identifier below the limit is new. -/
theorem not_unused_of_limit {next limit id : Nat} (full : limit ≤ next) (below : id < limit) :
    ¬ Unused next id := by
  simp only [unused_iff]
  omega

/-- An identifier inside the limit keeps the mark inside it. -/
theorem advance_le {next limit id : Nat} (within : next ≤ limit) (fits : id < limit) :
    advance next id ≤ limit := by
  simp only [advance]
  omega

/-- An exhausted mark stays exhausted: advancing never wraps. -/
theorem limit_le_advance {next limit : Nat} (full : limit ≤ next) (id : Nat) :
    limit ≤ advance next id :=
  Nat.le_trans full (le_advance next id)

/-- A new identifier inside the limit leaves room: the mark is below the
limit. -/
theorem lt_limit_of_unused {next limit id : Nat} (fresh : Unused next id) (fits : id < limit) :
    next < limit :=
  Nat.lt_of_le_of_lt fresh fits

/-! ### Live identifiers stay below the mark -/

/-- Every live identifier in `ids` is below the mark `next`. -/
def Below (next : Nat) (ids : List Nat) : Prop := ∀ id ∈ ids, id < next

/-- A new identifier is not live. -/
theorem Below.not_mem {next : Nat} {ids : List Nat} (below : Below next ids) {id : Nat}
    (fresh : Unused next id) : id ∉ ids :=
  fun live => Nat.not_le.mpr (below id live) fresh

/-- A later mark is above every live identifier too. -/
theorem Below.mono {next later : Nat} {ids : List Nat} (below : Below next ids)
    (mono : next ≤ later) : Below later ids :=
  fun id live => Nat.lt_of_lt_of_le (below id live) mono

/-- Fewer live identifiers stay below the mark. -/
theorem Below.subset {next : Nat} {ids kept : List Nat} (below : Below next ids)
    (sub : kept ⊆ ids) : Below next kept :=
  fun id live => below id (sub live)

/-- Using an identifier keeps every live identifier, the new one included,
below the advanced mark. -/
theorem Below.advance {next : Nat} {ids : List Nat} (below : Below next ids) (id : Nat) :
    Below (Admission.advance next id) (ids ++ [id]) := by
  intro x live
  rcases List.mem_append.mp live with old | new
  · exact Nat.lt_of_lt_of_le (below x old) (le_advance next id)
  · rw [List.mem_singleton.mp new]
    exact lt_advance next id

/-- Erasing rows leaves the mark, and the identifiers left stay below it. An
erased identifier is not new again: it is below the unchanged mark. -/
theorem Below.eraseWhere {α : Type} {key : α → Nat} {next : Nat} {rows : List α}
    (below : Below next (rows.map key)) (gone : α → Bool) :
    Below next ((Admission.eraseWhere gone rows).map key) :=
  below.subset (List.map_subset key (eraseWhere_subset gone rows))

/-- The same for erasure by key. -/
theorem Below.eraseKey {α K : Type} [BEq K] {key : α → Nat} {next : Nat} {rows : List α}
    (below : Below next (rows.map key)) (by_ : α → K) (k : K) :
    Below next ((Admission.eraseKey by_ k rows).map key) :=
  below.subset (List.map_subset key (eraseKey_subset by_ k rows))

/-! ## A free identifier among current reservations -/

/-- The least identifier among `0 .. n` that `taken` does not reserve. A
representation bound belongs in `taken`: an identifier it cannot hold is
taken. -/
def firstFree (n : Nat) (taken : Nat → Bool) : Option Nat :=
  (List.range (n + 1)).find? (fun k => !taken k)

/-- What the search finds is free and among the candidates. -/
theorem firstFree_free {n : Nat} {taken : Nat → Bool} {id : Nat}
    (found : firstFree n taken = some id) : taken id = false ∧ id ≤ n := by
  have free := List.find?_some found
  have member := List.mem_of_find?_eq_some found
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at free
  exact ⟨free, Nat.le_of_lt_succ (List.mem_range.mp member)⟩

/-- What the search finds is the least free identifier. -/
theorem firstFree_least {n : Nat} {taken : Nat → Bool} {id : Nat}
    (found : firstFree n taken = some id) {j : Nat} (smaller : j < id) : taken j = true := by
  unfold firstFree at found
  obtain ⟨_, w, hw, at_w, before⟩ := List.find?_eq_some_iff_getElem.mp found
  have same : w = id := by simpa using at_w
  subst same
  have := before j smaller
  simpa using this

/-- The search fails only when every candidate is taken. -/
theorem firstFree_eq_none {n : Nat} {taken : Nat → Bool} :
    firstFree n taken = none ↔ ∀ k ≤ n, taken k = true := by
  simp only [firstFree, List.find?_eq_none, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.not_eq_false]
  exact ⟨fun all k le => all k (Nat.lt_succ_of_le le),
    fun all k lt => all k (Nat.le_of_lt_succ lt)⟩

/-- Among at most `n` reservations, the `n + 1` candidates hold a free
identifier: every taken candidate is one of the `held` identifiers. -/
theorem firstFree_some {n : Nat} {taken : Nat → Bool} {held : List Nat}
    (few : held.length ≤ n) (cover : ∀ k ≤ n, taken k = true → k ∈ held) :
    ∃ id, firstFree n taken = some id := by
  cases found : firstFree n taken with
  | some id => exact ⟨id, rfl⟩
  | none =>
    exfalso
    have all := firstFree_eq_none.mp found
    have sub : List.range (n + 1) ⊆ held := fun k member =>
      cover k (Nat.le_of_lt_succ (List.mem_range.mp member))
        (all k (Nat.le_of_lt_succ (List.mem_range.mp member)))
    have := List.Nodup.length_le_of_subset List.nodup_range sub
    simp only [List.length_range] at this
    omega

end Admission
