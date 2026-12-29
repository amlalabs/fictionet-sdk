import NetProofs.Acceptance.LentMemory

/-! # What a run takes of lent octets

`Spent` and `Short` say what a run takes of the octets a heap has left, for every heap that has any to count
(`Lends`). Of any other heap they say nothing. -/

open Aeneas Aeneas.Std Result
open NetAccept

set_option autoImplicit false

namespace NetCalls

universe u

/-- The octets that are enough for `n` values of `T`; no number is when no memory is that large. -/
noncomputable def costOf (T A : Type) (n : Usize) : ℕ∞ :=
  match fictionet_block.room.octets T A n with
  | some octets => octets.val
  | none => ⊤

theorem costOf_enough {T A : Type} {n octets : Usize} (enough : EnoughFor T A n octets) : costOf T A n = octets.val := by
  have is : fictionet_block.room.octets T A n = some octets := Library.ok_inj enough
  rw [costOf, is]

theorem enough_costOf {T A : Type} {n : Usize} {left : Nat} (has : costOf T A n ≤ left) :
    ∃ octets, EnoughFor T A n octets ∧ octets.val ≤ left := by
  unfold costOf at has
  cases is : fictionet_block.room.octets T A n with
  | none => simp [is] at has
  | some octets => exact ⟨octets, congrArg ok is, by simpa [is] using has⟩

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {start h h' : H} {one two : ℕ∞}

/-- From `start` to `h` the heap gave up to `cost` octets. -/
def Spent (heap : fictionet_net.iface.heap.Heap H A) (start h : H) (cost : ℕ∞) : Prop :=
  ∀ left, Lends heap left → (left start : ℕ∞) ≤ left h + cost

/-- The heap had fewer than `cost` octets at `start`. -/
def Short (heap : fictionet_net.iface.heap.Heap H A) (start : H) (cost : ℕ∞) : Prop :=
  ∀ left, Lends heap left → (left start : ℕ∞) < cost

theorem Spent.trans (first : Spent heap start h one) (second : Spent heap h h' two) : Spent heap start h' (one + two) :=
  fun left lends => (first left lends).trans <| by
    rw [add_comm one, ← add_assoc]
    gcongr
    exact second left lends

theorem Spent.short (first : Spent heap start h one) (second : Short heap h two) : Short heap start (one + two) :=
  fun left lends => by
    by_cases all : one = ⊤
    · simp [all]
    · rw [add_comm]
      exact (first left lends).trans_lt ((ENat.add_lt_add_iff_right all).mpr (second left lends))

theorem Short.mono (short : Short heap start one) (less : one ≤ two) : Short heap start two :=
  fun left lends => (short left lends).trans_le less

/-- A request takes what is enough for it, and is refused only when there is less. -/
private theorem request_cost {T X : Type} {n : Usize} {run : Result (Option X × H)} {given}
    (grants : ∀ left, Lends heap left → ∀ octets, EnoughFor T A n octets → octets.val ≤ left h →
      ∃ x h', run = ok (some x, h') ∧ left h ≤ left h' + octets.val) (ran : run = ok (given, h')) :
    given.elim (Short heap h (costOf T A n)) fun _ => Spent heap h h' (costOf T A n) := by
  cases given with
  | some x =>
    intro left lends
    by_cases has : costOf T A n ≤ left h
    · obtain ⟨octets, enough, has⟩ := enough_costOf has
      obtain ⟨_, _, granted, kept⟩ := grants left lends octets enough has
      cases Library.ok_inj (ran.symm.trans granted)
      rw [costOf_enough enough]
      exact_mod_cast kept
    · exact (le_of_not_ge has).trans le_add_self
  | none =>
    intro left lends
    by_contra has
    obtain ⟨octets, enough, has⟩ := enough_costOf (not_lt.mp has)
    obtain ⟨_, _, granted, _⟩ := grants left lends octets enough has
    cases Library.ok_inj (ran.symm.trans granted)

theorem places_cost {T : Type} {clone : core.clone.Clone T} (copies : ∀ x, clone.clone x = ok x) {n : Usize} {value : T}
    {given} (run : heap.places clone h n value = ok (given, h')) :
    given.elim (Short heap h (costOf T A n)) fun _ => Spent heap h h' (costOf T A n) :=
  request_cost (fun _ lends octets => lends.places clone copies h n octets value) run

theorem room_cost {T : Type} {n : Usize} {given} (run : heap.room (T := T) h n = ok (given, h')) :
    given.elim (Short heap h (costOf T A n)) fun _ => Spent heap h h' (costOf T A n) :=
  request_cost (fun _ lends octets => lends.room h n octets) run

end NetCalls
