module

public import WirePrelude

@[expose] public section

set_option autoImplicit false

/-! Work of shared wire primitives in list visits and scalar arithmetic
operations. Integer widths are mathematical here. These counters do not
assert that arbitrary-width multiplication/division costs one CPU instruction.
The carry-fold counter follows the actual recursive carry reduction, rather
than treating checksum finalization as one operation.
-/

namespace Wire.Work

def carries (value : Nat) : Nat :=
  if value < 65536 then 1 else 5 + carries (value % 65536 + value / 65536)
termination_by value
decreasing_by omega

theorem carries_bound (value : Nat) : carries value ≤ 5 * value + 1 := by
  induction value using Nat.strongRecOn with
  | ind value ih =>
    rw [carries]
    split
    · omega
    · rename_i large
      have smaller : value % 65536 + value / 65536 < value := by omega
      have := ih _ smaller
      omega

theorem words_sum_bound (bytes : Bytes) : (words16 bytes).sum ≤ 65535 * bytes.length := by
  induction bytes using words16.induct with
  | case1 => simp [words16]
  | case2 a =>
    have := val_lt a
    simp only [words16, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega
  | case3 a b rest ih =>
    have av := val_lt a
    have bv := val_lt b
    simp only [words16, List.sum_cons, List.length_cons]
    omega

/-- Word formation, the sum fold, carry reduction and the final complement.
The first term charges five operations per input octet, including odd tails. -/
def checksum (bytes : Bytes) : Nat := 5 * bytes.length + carries (words16 bytes).sum + 1

theorem checksum_bound (bytes : Bytes) : checksum bytes ≤ 327680 * bytes.length + 2 := by
  have sum := words_sum_bound bytes
  have folding := carries_bound (words16 bytes).sum
  unfold checksum
  omega

/-- The result remains the shared RFC 1071 checksum; this relation only
adds the traversal cost and does not replace checksum arithmetic. -/
def Checksum (bytes : Bytes) (value cost : Nat) : Prop :=
  value = internetChecksum bytes ∧ cost = checksum bytes

theorem checksum_work {bytes : Bytes} {value cost : Nat}
    (execution : Checksum bytes value cost) :
    value = internetChecksum bytes ∧ cost ≤ 327680 * bytes.length + 2 := by
  refine ⟨execution.1, ?_⟩
  rw [execution.2]
  exact checksum_bound bytes

/-- Big- and little-endian reading both have one recursive/fold visit per
octet; extraction also charges the consumed span prefix. -/
def span (s : Span) (bytes : Bytes) : Nat :=
  min s.start bytes.length + min s.len (bytes.length - s.start) + 2

theorem span_bound (s : Span) (bytes : Bytes) : span s bytes ≤ bytes.length + 2 := by
  unfold span
  omega

end Wire.Work
