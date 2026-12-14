import Keys.Spec.ProtoSpec
import Keys.Spec.ProtoSpec.Tail7

/-! # Scalar multiplication in pieces

`edwardsMul` halves its scalar at each step. Running it on a scalar `n` is
the same as running it on the scalar's top bits `n / 2 ^ j` and then doing
the remaining `j` double-and-add steps on the low bits. The key witnesses
use this to check a long multiplication as a chain of short ones. -/

section

namespace Keys

/-- One double-and-add step of `edwardsMul`: double the point, then add `q`
when the low bit of `n` is set. -/
def protoSpec_witness_mulStep (p a d : Nat) (q : Nat × Nat) (n : Nat) (point : Nat × Nat) :
    Nat × Nat :=
  let twice := edwardsAdd p a d point point
  if n % 2 = 0 then twice else edwardsAdd p a d twice q

/-- The last `j` steps of `edwardsMul p a d n q`, starting from the point
that the top bits `n / 2 ^ j` give. -/
def protoSpec_witness_mulFrom (p a d : Nat) (q start : Nat × Nat) : Nat → Nat → Nat × Nat
  | _, 0 => start
  | n, j + 1 => protoSpec_witness_mulStep p a d q n (protoSpec_witness_mulFrom p a d q start (n / 2) j)

/-- `edwardsMul` on `n` is `edwardsMul` on its top bits followed by the
remaining steps, when the top bits are not zero. -/
theorem protoSpec_witness_mul_split (p a d : Nat) (q : Nat × Nat) :
    ∀ (j n m : Nat), n / 2 ^ j = m → m ≠ 0 →
      edwardsMul p a d n q = protoSpec_witness_mulFrom p a d q (edwardsMul p a d m q) n j := by
  intro j
  induction j with
  | zero =>
    intro n m top _
    simp only [Nat.pow_zero, Nat.div_one] at top
    subst top
    rfl
  | succ j ih =>
    intro n m top nonzero
    have halved : n / 2 / 2 ^ j = m := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact top
    have positive : n ≠ 0 := by
      intro zero
      subst zero
      have zeroTop : m = 0 := by rw [← top]; simp
      exact nonzero zeroTop
    conv_lhs => rw [edwardsMul]
    simp only [positive, ↓reduceDIte]
    rw [ih (n / 2) m halved nonzero]
    rfl

end Keys

end
