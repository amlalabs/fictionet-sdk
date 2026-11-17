module

public import EntropySpec

@[expose] public section

/-!
# Runs of the random stream

What holds for every sequence of calls on core's stream.

* Memory: a stream is 32 seed bytes and a position, and no state the API
  reaches stands past the end of its keystream
  (`StreamObligations.reaches_within`).
* Refinement: every state the API reaches stands for a stream the spec
  reaches from the same root seed (`StreamObligations.reaches_spec`), so it is
  the root seed followed along a fork path (`StreamObligations.reaches_derive`).
* Progress: while the bytes fit in the keystream every fixed-size draw and
  every fork returns (`StreamObligations.fill_returns`,
  `StreamObligations.fork_returns`). `random_below` returns as soon as one
  word is accepted (`randomBelow_returns`); for a bound that divides 2^64 the
  first word always is (`randomBelow_first_word`).

Two limits are part of the design and stay as hypotheses. A stream ends
after `keystreamLength` = 2^70 bytes and a draw past the end does not
return. Rejection sampling for a bound that does not divide 2^64 ends only
when the generator produces an accepted word; each word is accepted with
probability above one half (`randomBelow_uniform`), which is a property of
the generator and not of this file.
-/

namespace EntropySpec

open Wire

/-- What a returning call tells about `Consumes`: it gave the spec's value,
the state stands for the stream advanced, and the bytes fit. -/
theorem Consumes.returned {M α : Type} {view : M → Stream} {call : Option (α × M)} {s : Stream}
    {n : Nat} {a b : α} {m' : M} (h : Consumes view call s n a) (ret : call = some (b, m')) :
    b = a ∧ view m' = s.skip n ∧ s.pos + n ≤ keystreamLength := by
  unfold Consumes at h
  split at h
  · rename_i fits
    obtain ⟨m'', eq, stands⟩ := h
    rw [eq] at ret
    cases ret
    exact ⟨rfl, stands, fits⟩
  · rw [h] at ret
    cases ret

/-- The states the Rust API reaches: `Reachable` with arguments the Rust
types can carry (a slice length below 2^32, a 64-bit bound). -/
inductive StreamImplementation.Reaches (i : StreamImplementation) : i.Machine → Prop
  | new (seed : Seed) : Reaches i (i.new seed)
  | clone {m : i.Machine} : Reaches i m → Reaches i (i.clone m)
  | fill {m m' : i.Machine} {n : Nat} {b : Bytes} :
      Reaches i m → n < 2 ^ 32 → i.fill m n = some (b, m') → Reaches i m'
  | randomU32 {m m' : i.Machine} {v : Nat} : Reaches i m → i.randomU32 m = some (v, m') → Reaches i m'
  | randomU64 {m m' : i.Machine} {v : Nat} : Reaches i m → i.randomU64 m = some (v, m') → Reaches i m'
  | randomF64Bits {m m' : i.Machine} {v : Nat} :
      Reaches i m → i.randomF64Bits m = some (v, m') → Reaches i m'
  | randomBelow {m m' : i.Machine} {bound v : Nat} :
      Reaches i m → bound < 2 ^ 64 → i.randomBelow m bound = some (v, m') → Reaches i m'
  | forkChild {m c m' : i.Machine} : Reaches i m → i.fork m = some (c, m') → Reaches i c
  | forkParent {m c m' : i.Machine} : Reaches i m → i.fork m = some (c, m') → Reaches i m'

theorem StreamImplementation.Reaches.reachable {i : StreamImplementation} {m : i.Machine}
    (r : i.Reaches m) : i.Reachable m := by
  induction r with
  | new seed => exact .new seed
  | clone _ ih => exact .clone ih
  | fill _ _ ret ih => exact .fill ih ret
  | randomU32 _ ret ih => exact .randomU32 ih ret
  | randomU64 _ ret ih => exact .randomU64 ih ret
  | randomF64Bits _ ret ih => exact .randomF64Bits ih ret
  | randomBelow _ _ ret ih => exact .randomBelow ih ret
  | forkChild _ ret ih => exact .forkChild ih ret
  | forkParent _ ret ih => exact .forkParent ih ret

variable {G : Generator} {i : StreamImplementation}

/-- Memory bound and refinement together. Every state the API reaches
stands for a stream inside its keystream, and for one the spec reaches from
some root seed. -/
theorem StreamObligations.reaches (h : StreamObligations G i) {m : i.Machine} (r : i.Reaches m) :
    (i.view m).pos ≤ keystreamLength ∧ ∃ root, Reachable G root (i.view m) := by
  induction r with
  | new seed =>
    rw [h.new_view]
    exact ⟨Nat.zero_le _, seed, .root⟩
  | @clone m r ih =>
    rw [h.clone_view m r.reachable]
    exact ih
  | @fill m m' n b r small ret ih =>
    obtain ⟨_, root, reach⟩ := ih
    obtain ⟨_, stands, fits⟩ := (h.fill_spec n small m r.reachable).returned ret
    rw [stands]
    exact ⟨fits, root, .step reach (op := .fill n) (out := .bytes (fill G (i.view m) n).1) rfl⟩
  | @randomU32 m m' v r ret ih =>
    obtain ⟨_, root, reach⟩ := ih
    obtain ⟨_, stands, fits⟩ := (h.randomU32_spec m r.reachable).returned ret
    rw [stands]
    exact ⟨fits, root,
      .step reach (op := .randomU32) (out := .value (randomU32 G (i.view m)).1) rfl⟩
  | @randomU64 m m' v r ret ih =>
    obtain ⟨_, root, reach⟩ := ih
    obtain ⟨_, stands, fits⟩ := (h.randomU64_spec m r.reachable).returned ret
    rw [stands]
    exact ⟨fits, root,
      .step reach (op := .randomU64) (out := .value (randomU64 G (i.view m)).1) rfl⟩
  | @randomF64Bits m m' v r ret ih =>
    obtain ⟨_, root, reach⟩ := ih
    obtain ⟨_, stands, fits⟩ := (h.randomF64Bits_spec m r.reachable).returned ret
    rw [stands]
    exact ⟨fits, root,
      .step reach (op := .randomF64Bits) (out := .value (randomF64Bits G (i.view m)).1) rfl⟩
  | @randomBelow m m' bound v r small ret ih =>
    obtain ⟨_, root, reach⟩ := ih
    have spec := h.randomBelow_spec bound small m r.reachable
    cases drawn : randomBelow G (i.view m) bound with
    | none =>
      rw [drawn] at spec
      simp only at spec
      rw [spec] at ret
      cases ret
    | some pair =>
      obtain ⟨value, after⟩ := pair
      rw [drawn] at spec
      simp only at spec
      split at spec
      · rename_i fits
        obtain ⟨m'', eq, stands⟩ := spec
        rw [eq] at ret
        cases ret
        rw [stands]
        refine ⟨fits, root, .step reach (op := .randomBelow bound) (out := .value v) ?_⟩
        simp [step, drawn]
      · rw [spec] at ret
        cases ret
  | @forkChild m c m' r ret ih =>
    obtain ⟨_, root, reach⟩ := ih
    have spec := h.fork_spec m r.reachable
    split at spec
    · obtain ⟨c', m'', eq, child, _⟩ := spec
      rw [eq] at ret
      cases ret
      rw [child]
      exact ⟨Nat.zero_le _, root,
        .child reach (op := .fork) (s' := (fork G (i.view m)).2) rfl⟩
    · rw [spec] at ret
      cases ret
  | @forkParent m c m' r ret ih =>
    obtain ⟨_, root, reach⟩ := ih
    have spec := h.fork_spec m r.reachable
    split at spec
    · rename_i fits
      obtain ⟨c', m'', eq, _, parent⟩ := spec
      rw [eq] at ret
      cases ret
      rw [parent]
      exact ⟨fits, root, .step reach (op := .fork) (out := .child (fork G (i.view m)).1) rfl⟩
    · rw [spec] at ret
      cases ret

/-- Memory bound. No state the API reaches stands past the end of its
keystream: the position is at most 2^70. -/
theorem StreamObligations.reaches_within (h : StreamObligations G i) {m : i.Machine}
    (r : i.Reaches m) : (i.view m).pos ≤ keystreamLength :=
  (h.reaches r).1

/-- Refinement. Every state the API reaches stands for a stream the spec
reaches. -/
theorem StreamObligations.reaches_spec (h : StreamObligations G i) {m : i.Machine}
    (r : i.Reaches m) : ∃ root, Reachable G root (i.view m) :=
  (h.reaches r).2

/-- Reproducibility for implementations: every reachable state draws from
the root seed followed along a fork path. -/
theorem StreamObligations.reaches_derive (h : StreamObligations G i) {m : i.Machine}
    (r : i.Reaches m) : ∃ root path, (i.view m).seed = derive G root path := by
  obtain ⟨root, reach⟩ := h.reaches_spec r
  exact ⟨root, reachable_derive G root _ reach⟩

/-! ## Progress -/

/-- While the bytes fit in the keystream, `fill` returns the spec's bytes. -/
theorem StreamObligations.fill_returns (h : StreamObligations G i) {m : i.Machine}
    (r : i.Reaches m) (n : Nat) (small : n < 2 ^ 32)
    (fits : (i.view m).pos + n ≤ keystreamLength) :
    ∃ m', i.fill m n = some ((fill G (i.view m) n).1, m') ∧ i.view m' = (i.view m).skip n := by
  have spec := h.fill_spec n small m r.reachable
  unfold Consumes at spec
  rw [ite_eq_left fits] at spec
  exact spec

/-- While 32 bytes fit in the keystream, `fork` returns the child and the
parent advanced. -/
theorem StreamObligations.fork_returns (h : StreamObligations G i) {m : i.Machine}
    (r : i.Reaches m) (fits : (i.view m).pos + 32 ≤ keystreamLength) :
    ∃ c m', i.fork m = some (c, m') ∧ i.view c = (fork G (i.view m)).1 ∧
      i.view m' = (fork G (i.view m)).2 := by
  have spec := h.fork_spec m r.reachable
  rw [ite_eq_left fits] at spec
  exact spec

/-- `random_below` returns as soon as one word from the position on is
accepted. -/
theorem randomBelow_returns (G : Generator) (s : Stream) (bound : Nat)
    (accepted : ∃ k, Accepts G s bound k) : (randomBelow G s bound).isSome = true := by
  unfold randomBelow
  split_ifs <;> rfl

open Classical in
/-- For a bound that divides 2^64 no word is rejected: the draw takes
exactly one word. -/
theorem randomBelow_first_word (G : Generator) (s : Stream) (bound : Nat) (positive : bound ≠ 0)
    (divides : threshold bound = 0) :
    randomBelow G s bound = some (wordAt G s 0 % bound, s.skip 8) := by
  have first : Accepts G s bound 0 := by
    unfold Accepts
    rw [divides]
    exact Nat.zero_le _
  have accepted : ∃ k, Accepts G s bound k := ⟨0, first⟩
  unfold randomBelow
  rw [ite_eq_right positive, dite_eq_left accepted]
  have zero : Nat.find accepted = 0 := (Nat.find_eq_zero accepted).mpr first
  rw [zero]

#print axioms StreamObligations.reaches
#print axioms StreamObligations.fill_returns
#print axioms StreamObligations.fork_returns
#print axioms randomBelow_returns
#print axioms randomBelow_first_word

end EntropySpec
