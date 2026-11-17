import EntropySpec

/-! # Facts about the entropy spec

Spec-only lemmas the stream's proofs (`Entropy.lean`) use. This file imports
no translation.
-/

namespace EntropyFacts

open EntropySpec

theorem pos_skip (s : Stream) (n : Nat) : (s.skip n).pos = s.pos + n := rfl

theorem seed_skip (s : Stream) (n : Nat) : (s.skip n).seed = s.seed := rfl

theorem window_one (gen : Generator) (seed : Seed) (pos : Nat) :
    gen.window seed pos 1 = [gen.byteAt seed pos] := by
  simp [Generator.window]

theorem window_succ (gen : Generator) (seed : Seed) (pos n : Nat) :
    gen.window seed pos (n + 1) = gen.byteAt seed pos :: gen.window seed (pos + 1) n := by
  rw [Nat.add_comm n 1, Generator.window_add, window_one]
  rfl

theorem window_four (gen : Generator) (seed : Seed) (pos : Nat) :
    gen.window seed pos 4 = [gen.byteAt seed pos, gen.byteAt seed (pos + 1),
      gen.byteAt seed (pos + 2), gen.byteAt seed (pos + 3)] := by
  simp only [window_succ]
  simp [Generator.window, Nat.add_assoc]

/-- The same lemma as `CryptoSpec.leNat_append`; `WirePrelude` has only the
one-byte case. -/
theorem leNat_append (a b : Wire.Bytes) : Wire.leNat (a ++ b) =
    Wire.leNat a + 256 ^ a.length * Wire.leNat b := by
  induction a with
  | nil => simp [Wire.leNat]
  | cons x a ih =>
    simp only [List.cons_append, Wire.leNat, ih, List.length_cons, pow_succ]
    ring

theorem wordAt_skip (gen : Generator) (s : Stream) (j : Nat) :
    wordAt gen (s.skip 8) j = wordAt gen s (j + 1) := by
  simp only [wordAt, Stream.skip]
  congr 2
  ring

/-- `randomBelow` for a nonzero bound: no return when no word reaches the
threshold; otherwise the first word that does, modulo the bound, and the
stream past it. -/
theorem randomBelow_cases (gen : Generator) (s : Stream) (bound : Nat) (hb : bound ≠ 0) :
    (randomBelow gen s bound = none ∧ ∀ k, wordAt gen s k < threshold bound) ∨
      ∃ k, (∀ j < k, wordAt gen s j < threshold bound) ∧ threshold bound ≤ wordAt gen s k ∧
        randomBelow gen s bound = some (wordAt gen s k % bound, s.skip (8 * (k + 1))) := by
  classical
  by_cases hex : ∃ k, Accepts gen s bound k
  · right
    refine ⟨Nat.find hex, fun j hj => ?_, Nat.find_spec hex, ?_⟩
    · have := Nat.find_min hex hj
      simp only [Accepts, not_le] at this
      exact this
    · simp only [randomBelow, hb, ↓reduceIte, hex, ↓reduceDIte]
  · left
    refine ⟨by simp only [randomBelow, hb, ↓reduceIte, hex, ↓reduceDIte], fun k => ?_⟩
    have : ¬ Accepts gen s bound k := fun h => hex ⟨k, h⟩
    simp only [Accepts, not_le] at this
    exact this

end EntropyFacts
