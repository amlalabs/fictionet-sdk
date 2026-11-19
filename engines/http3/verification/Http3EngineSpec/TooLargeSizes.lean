import Http3EngineSpec

/-!
The sizes a `sectionTooLarge` input can carry (RFC 9114 section 4.2.2; RFC
9204 section 4.5). Its size is the sum of `representationMinimum` over
representations actually read, and each counts its name and value plus 32.
So the size is 0 or at least 32, and every size from 32 up is the size of
a section whose octet length is a variable-length integer: static indexed
lines of 32 each, then one literal line with a static name for the rest.
-/

namespace Http3Engine.Interface

open Qpack

/-- A static indexed field line, `11000000` (RFC 9204 section 4.5.2). -/
theorem parse_indexed (lim : Qpack.Limits) (rest : Bytes) :
    Qpack.parseRep lim (0xC0 :: rest) = .ok (.indexed (.static 0), rest) := by
  simp [Qpack.parseRep, Qpack.readInt]

/-- A literal field line with static name 0 and a value of `r` zero octets,
`01010000`, then the value as an 8-bit prefix string (RFC 9204 sections
4.1.2 and 4.5.4). -/
theorem parse_named (r : Nat) (small : r < 32) (rest : Bytes) :
    Qpack.parseRep Qpack.floorLimits ((0x50 : UInt8) :: UInt8.ofNat r :: (List.replicate r 0 ++ rest)) =
      .ok (.literalRef false (.static 0) (List.replicate r 0), rest) := by
  have hr : (UInt8.ofNat r).toNat = r := by simp; omega
  simp only [Qpack.parseRep, Qpack.readInt, Qpack.readStr8, Qpack.readStr]
  have m1 : r % 128 = r := Nat.mod_eq_of_lt (by omega)
  have m2 : r / 128 = 0 := Nat.div_eq_of_lt (by omega)
  have t : List.take r (List.replicate r (0 : UInt8) ++ rest) = List.replicate r 0 := by
    rw [List.take_append_of_le_length (by simp)]; simp
  have d : List.drop r (List.replicate r (0 : UInt8) ++ rest) = rest := by
    rw [List.drop_append_of_le_length (by simp)]; simp
  simp [hr, Qpack.floorLimits, m1, m2, show r < 127 by omega, show ¬ 4096 < r by omega, t, d]

/-- The lines of the witness: `k` static indexed lines, then the literal. -/
def sizeLines (k r : Nat) : List Rep :=
  List.replicate k (.indexed (.static 0)) ++ [.literalRef false (.static 0) (List.replicate r 0)]

def sizeBytes (k r : Nat) : Bytes :=
  List.replicate k 0xC0 ++ ((0x50 : UInt8) :: UInt8.ofNat r :: List.replicate r 0)

theorem indexed_lines (lim : Qpack.Limits) (k : Nat) {rest : Bytes} {reps : List Rep}
    (tail : Qpack.Streaming.Representations lim rest reps) :
    Qpack.Streaming.Representations lim (List.replicate k 0xC0 ++ rest)
      (List.replicate k (.indexed (.static 0)) ++ reps) := by
  induction k with
  | zero => simpa using tail
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact .cons (parse_indexed lim _) ih

theorem size_reads (k r : Nat) (small : r < 32) :
    Qpack.Interface.readReps Qpack.floorLimits (sizeBytes k r) = .ok (sizeLines k r) := by
  have last : Qpack.Streaming.Representations Qpack.floorLimits
      ((0x50 : UInt8) :: UInt8.ofNat r :: List.replicate r 0)
      [.literalRef false (.static 0) (List.replicate r 0)] := by
    have p := parse_named r small []
    simp only [List.append_nil] at p
    exact .cons p .nil
  exact Qpack.Streaming.representations_read (indexed_lines _ k last) _ (Nat.le_refl _)

theorem size_sum (k r : Nat) : ((sizeLines k r).map representationMinimum).sum = 32 * k + (r + 32) := by
  induction k with
  | zero => simp [sizeLines, representationMinimum]
  | succ k ih =>
    simp only [sizeLines, List.replicate_succ, List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [representationMinimum]
    omega

theorem size_length (k r : Nat) : (sizeBytes k r).length = k + r + 2 := by
  simp [sizeBytes]
  omega

/-- Every size from 32 up, below 2^64, is the size of some section the
reader can read, with an octet length that is a variable-length integer. -/
theorem size_exists {m : Nat} (low : 32 ≤ m) (high : m < 2 ^ 64) :
    ∃ bytes lines, VarInt bytes.length ∧ Qpack.Interface.readReps Qpack.floorLimits bytes = .ok lines ∧
      (lines.map representationMinimum).sum = m := by
  refine ⟨sizeBytes ((m - 32) / 32) ((m - 32) % 32), sizeLines ((m - 32) / 32) ((m - 32) % 32), ?_,
    size_reads _ _ (Nat.mod_lt _ (by decide)), ?_⟩
  · rw [size_length]
    unfold VarInt
    have : Http3Spec.varintMax = 2 ^ 62 - 1 := by simp [Http3Spec.varintMax, Wire.Varint.max]
    rw [this]
    omega
  · rw [size_sum]
    omega

/-- A size that is not 0 is at least 32: every line counts at least 32. -/
theorem size_floor (lines : List Rep) (nonzero : (lines.map representationMinimum).sum ≠ 0) :
    32 ≤ (lines.map representationMinimum).sum := by
  cases lines with
  | nil => simp at nonzero
  | cons l rest =>
    have : 32 ≤ representationMinimum l := by
      cases l <;> simp [representationMinimum]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The core steps of `sectionTooLarge` below 2^64: exactly the ready ones
whose size is at least 32. The successor never depends on the size. -/
theorem sectionTooLarge_iff {c : Config} {s s' : Connection} {id m : Nat} (high : m < 2 ^ 64) :
    CoreStep c s (.sectionTooLarge id m) s' ↔
      s' = receiveSectionTooLarge c s id ∧ SectionTooLargeReady c s id m ∧ 32 ≤ m := by
  constructor
  · intro h
    cases h with
    | sectionTooLarge _ limits bytes lines _ _ ready =>
      refine ⟨rfl, ready, size_floor lines ?_⟩
      have := ready.1
      omega
  · rintro ⟨rfl, ready, low⟩
    obtain ⟨bytes, lines, bound, parsed, sum⟩ := size_exists low high
    have core := CoreStep.sectionTooLarge (c := c) s id Qpack.floorLimits bytes lines bound parsed
      (by rw [sum]; exact ready)
    rw [sum] at core
    exact core

/-- The reader's side of the `sectionTooLarge` clause of `InDomain`: a size
of 2^64 or more steps exactly as 2^64 - 1 does, under a field section limit
below 2^62. A reader whose sum passes 64 bits delivers 2^64 - 1, which is in
the domain, and loses nothing. -/
theorem sectionTooLarge_saturate {c : Config} {s s' : Connection} {id m : Nat} (small : c.fieldMax < 2 ^ 62)
    (big : 2 ^ 64 ≤ m) (h : CoreStep c s (.sectionTooLarge id m) s') :
    CoreStep c s (.sectionTooLarge id (2 ^ 64 - 1)) s' ∧ InDomain (.sectionTooLarge id (2 ^ 64 - 1)) := by
  refine ⟨?_, show 2 ^ 64 - 1 < 2 ^ 64 by omega⟩
  cases h with
  | sectionTooLarge _ _ _ _ _ _ ready =>
    obtain ⟨_, rest⟩ := ready
    exact (sectionTooLarge_iff (by omega)).mpr ⟨rfl, ⟨by omega, rest⟩, by omega⟩

/-- The taken side of saturation: when the reader has read lines whose sum
passes 64 bits and delivers 2^64 - 1, every core step at 2^64 - 1 is a core
step at the sum actually read, with the same successor. With
`sectionTooLarge_saturate` the two sizes step alike. -/
theorem sectionTooLarge_unsaturate {c : Config} {s s' : Connection} {id : Nat} {limits : Qpack.Limits}
    {bytes : Bytes} {lines : List Rep} (lengthBound : VarInt bytes.length)
    (parsed : Qpack.Interface.readReps limits bytes = .ok lines)
    (big : 2 ^ 64 ≤ (lines.map representationMinimum).sum) (small : c.fieldMax < 2 ^ 62)
    (h : CoreStep c s (.sectionTooLarge id (2 ^ 64 - 1)) s') :
    CoreStep c s (.sectionTooLarge id (lines.map representationMinimum).sum) s' := by
  obtain ⟨rfl, ⟨_, rest⟩, _⟩ := (sectionTooLarge_iff (by omega)).mp h
  exact .sectionTooLarge s id limits bytes lines lengthBound parsed ⟨by omega, rest⟩

/-- Both sides at once: for lines the reader has read whose sum passes 64
bits, the core steps at the sum and at 2^64 - 1 are the same. -/
theorem sectionTooLarge_saturate_iff {c : Config} {s s' : Connection} {id : Nat} {limits : Qpack.Limits}
    {bytes : Bytes} {lines : List Rep} (lengthBound : VarInt bytes.length)
    (parsed : Qpack.Interface.readReps limits bytes = .ok lines)
    (big : 2 ^ 64 ≤ (lines.map representationMinimum).sum) (small : c.fieldMax < 2 ^ 62) :
    CoreStep c s (.sectionTooLarge id (lines.map representationMinimum).sum) s' ↔
      CoreStep c s (.sectionTooLarge id (2 ^ 64 - 1)) s' :=
  ⟨fun h => (sectionTooLarge_saturate small big h).1, sectionTooLarge_unsaturate lengthBound parsed big small⟩

#print axioms sectionTooLarge_iff
#print axioms sectionTooLarge_saturate
#print axioms sectionTooLarge_unsaturate
#print axioms sectionTooLarge_saturate_iff

end Http3Engine.Interface
