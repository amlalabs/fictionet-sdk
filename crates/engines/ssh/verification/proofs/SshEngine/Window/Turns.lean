import SshEngine.Top.Window

/-! # What the packets of one side say about channels, one turn at a time

A number is used for one channel after the other. The packets that end its use
cut the list into those channels' parts. -/

open Aeneas Aeneas.Std
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.Window

/-- What one packet does to number `n` of the side it goes to. -/
inductive Turn where
  | ends (n : U32)
  /-- Window for number `n`, or data to it. -/
  | octets (n : U32) (count : Nat)
  /-- The confirmation that number `peer` joins number `n`. -/
  | joins (n peer : U32)
  deriving DecidableEq

def ended (n : U32) (turns : List Turn) : Nat := turns.count (.ends n)

/-- What came after the first `k` ends of number `n`. -/
def later (n : U32) : Nat → List Turn → List Turn
  | 0, turns => turns
  | _ + 1, [] => []
  | k + 1, turn :: turns => if turn = .ends n then later n k turns else later n (k + 1) turns

/-- What came since the last end of number `n`. -/
def recent (n : U32) (turns : List Turn) : List Turn := later n (ended n turns) turns

/-- The octets for number `n`. -/
def total (n : U32) (turns : List Turn) : Nat :=
  (turns.map fun | .octets m count => if m = n then count else 0 | _ => 0).sum

variable {n p q peer : U32} {k j c : Nat} {xs ys : List Turn} {turn : Turn}

theorem total_reverse : total n xs.reverse = total n xs := by simp [total]

theorem total_sublist (h : xs.Sublist ys) : total n xs ≤ total n ys := (h.map _).sum_le_sum (by simp)

@[simp] theorem ended_append : ended n (xs ++ ys) = ended n xs + ended n ys := List.count_append ..

theorem later_append (h : k ≤ ended n xs) : later n k (xs ++ ys) = later n k xs ++ ys := by
  induction xs generalizing k <;> cases k <;> grind [later, ended]

theorem later_nil (h : ended n xs < k) : later n k xs = [] := by
  induction xs generalizing k <;> cases k <;> grind [later, ended]

theorem later_step : (later n (k + 1) xs).Sublist (later n k xs) := by
  induction xs generalizing k <;> cases k <;> grind [later]

theorem later_anti (h : j ≤ k) : (later n k xs).Sublist (later n j xs) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact later_step.trans ih

theorem later_sublist (h : xs.Sublist ys) : (later n k xs).Sublist (later n k ys) := by
  induction h generalizing k with
  | slnil => exact .refl _
  | cons y _ ih => cases k <;> grind [later, later_step.trans]
  | cons_cons y _ ih => cases k <;> grind [later]

/-- A turn that the longer list has no more often stands behind the same end. -/
theorem mem_later (h : xs.Sublist ys) (same : xs.count turn = ys.count turn)
    (cuts : ended n xs = ended n ys) (_ : turn ≠ .ends n) (late : turn ∈ later n k ys) :
    turn ∈ later n k xs := by
  induction h generalizing k with
  | slnil => exact late
  | cons y sub _ =>
    have := sub.count_le turn
    have := sub.count_le (.ends n)
    cases k <;> grind [later, ended]
  | cons_cons y _ _ => cases k <;> grind [later, ended]

theorem recent_end : recent n (xs ++ [.ends n]) = [] := by
  have all : later n (ended n xs + 1) (xs ++ [.ends n]) = [] := by
    induction xs <;> grind [later, ended]
  simpa [recent, ended] using all

theorem recent_append (h : ended n ys = 0) : recent n (xs ++ ys) = recent n xs ++ ys := by
  rw [recent, ended_append, h, Nat.add_zero, later_append (Nat.le_refl _), recent]

theorem recent_one (h : turn ≠ .ends n) : recent n (xs ++ [turn]) = recent n xs ++ [turn] :=
  recent_append (by simp [ended, h])

/-- The octets for number `n` after its first `k` ends. -/
def allowed (n : U32) (k : Nat) (turns : List Turn) : Nat := total n (later n k turns)

/-- The octets for number `n` since its last end. -/
def spent (n : U32) (turns : List Turn) : Nat := total n (recent n turns)

theorem spent_sublist (h : xs.Sublist ys) (cuts : ended n xs = ended n ys) :
    spent n xs ≤ spent n ys := by
  rw [spent, recent, cuts]
  exact total_sublist (later_sublist h)

/-- Number `peer` joined number `n` since the last end of that. -/
def Joins (n peer : U32) (turns : List Turn) : Prop := .joins n peer ∈ recent n turns

/-! What one more turn does to each of these. -/

@[grind =] theorem ended_octets : ended n (xs ++ [.octets p c]) = ended n xs := by simp [ended]
@[grind =] theorem ended_joins : ended n (xs ++ [.joins p q]) = ended n xs := by simp [ended]
@[grind =] theorem ended_ends :
    ended n (xs ++ [.ends p]) = ended n xs + if p = n then 1 else 0 := by grind [ended]

theorem allowed_anti (h : j ≤ k) : allowed n k xs ≤ allowed n j xs := total_sublist (later_anti h)

@[grind =] theorem allowed_octets : allowed n k (xs ++ [.octets p c]) =
    allowed n k xs + if p = n ∧ k ≤ ended n xs then c else 0 := by
  by_cases h : k ≤ ended n xs
  · simp [allowed, later_append h, total, h]
  · rw [allowed, allowed, later_nil (by simp_all [ended]), later_nil (by omega)]
    simp [total, h]

@[grind =] theorem allowed_ends : allowed n k (xs ++ [.ends p]) = allowed n k xs := by
  by_cases h : k ≤ ended n xs
  · simp [allowed, later_append h, total]
  rw [allowed, allowed, later_nil (Nat.lt_of_not_le h)]
  by_cases last : k = ended n xs + 1 ∧ p = n
  · obtain ⟨rfl, rfl⟩ := last
    simpa [recent, ended] using congrArg (total p) (recent_end (n := p) (xs := xs))
  · rw [later_nil (by grind)]

@[grind =] theorem spent_octets : spent n (xs ++ [.octets p c]) =
    spent n xs + if p = n then c else 0 := by
  simp [spent, recent_one, total]

@[grind =] theorem spent_joins : spent n (xs ++ [.joins p q]) = spent n xs := by
  simp [spent, recent_one, total]

@[grind =] theorem spent_ends : spent n (xs ++ [.ends p]) = if p = n then 0 else spent n xs := by
  by_cases h : p = n
  · subst p; simp [spent, recent_end, total]
  · simp [spent, recent_one, total, h]

@[grind =] theorem joins_octets : Joins n peer (xs ++ [.octets p c]) ↔ Joins n peer xs := by
  simp [Joins, recent_one]

@[grind =] theorem joins_joins : Joins n peer (xs ++ [.joins p q]) ↔
    Joins n peer xs ∨ (p = n ∧ q = peer) := by
  simp [Joins, recent_one, eq_comm]

@[grind =] theorem joins_ends : Joins n peer (xs ++ [.ends p]) ↔ p ≠ n ∧ Joins n peer xs := by
  by_cases h : p = n
  · subst p; simp [Joins, recent_end]
  · simp [Joins, recent_one, h]

end SshEngine.Window
