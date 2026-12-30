import Aeneas

/-! # As many numbers as a list has members -/

set_option autoImplicit false

namespace DnsResolver

/-- If each number below `k` belongs to some member of a list, and no member has two numbers,
the list has at least `k` members. -/
theorem few {α : Type} {xs : List α} {k : Nat} {Has : Nat → α → Prop}
    (one : ∀ i j x, Has i x → Has j x → i = j) (all : ∀ i < k, ∃ x ∈ xs, Has i x) :
    k ≤ xs.length := by
  choose at_ member has using fun i : Fin k => all i i.isLt
  have distinct : ((List.finRange k).map at_).Nodup :=
    (List.nodup_finRange k).map fun i j same => Fin.ext (one i j (at_ i) (has i) (same ▸ has j))
  simpa using (List.subperm_of_subset distinct fun x mem => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 mem
    exact member i).length_le

end DnsResolver
