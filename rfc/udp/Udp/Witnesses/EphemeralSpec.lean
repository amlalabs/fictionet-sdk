import Udp.Witnesses.Fixtures

section

namespace Udp.Ephemeral
/-! ## Facts about the rules -/

/-- The traditional algorithm checks the range from `next_ephemeral` upward,
going on at `min_ephemeral` after `max_ephemeral`. -/
example : traditionalPorts ⟨1024, 1027, by decide, by decide, by decide⟩ 1026 = [1026, 1027, 1024, 1025] := by
  decide

/-- Algorithm 3 checks the range from `min_ephemeral + (next_ephemeral +
offset) % num_ephemeral` upward. -/
example : hashPorts ⟨1024, 1027, by decide, by decide, by decide⟩ 32 1 2 = [1027, 1024, 1025, 1026] := by
  decide

/-- Algorithm 4's `table[index]` goes from 65535 to 0. -/
example : doubleHashPorts ⟨1024, 1027, by decide, by decide, by decide⟩ 32 0 65535 =
    [1024 + 65535 % 4, 1024, 1025, 1026] := by
  decide

/-- Algorithm 5 moves `next_ephemeral` on by `random() % N + 1` before each
port. -/
example : incrementPorts ⟨1024, 1027, by decide, by decide, by decide⟩ 32 500 0 [0, 1, 2, 3] =
    [1025, 1027, 1026, 1026] := by
  decide

/-- RFC 6056 5: a system with large lists of unavailable ports, or that excludes
all IANA Registered Ports without modification, may not use Algorithm 1; it may
use Algorithm 3. -/
example : ¬ ({ range := Range.whole, algorithm := .simple, largeLists := true } : Facts).Permitted :=
  fun h => h (Or.inl rfl) rfl

example (u : List Nat) (hu : ∀ p, Registered p → p ∈ u) :
    ¬ ({ range := Range.whole, algorithm := .simple, unavailable := u } : Facts).Permitted :=
  fun h => h (Or.inr hu) rfl

example : ({ range := Range.whole, algorithm := .hash, largeLists := true } : Facts).Permitted :=
  fun _ h => by cases h

end Udp.Ephemeral

end
