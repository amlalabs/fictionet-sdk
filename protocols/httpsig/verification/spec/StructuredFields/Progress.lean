module

public import StructuredFields

@[expose] public section

namespace StructuredFields

private theorem scan_suffix_le (test : Char → Bool) (input : List Char) :
    (takeWhile test input).2.length ≤ input.length := by
  have parts := congrArg List.length (scan_reconstruct (takeWhile_sound test input))
  simp only [List.length_append] at parts
  omega

private theorem numberTail_suffix_le (negative : Bool) (whole input : List Char)
    (value : Bare) (tail : List Char) (read : numberTail negative whole input = some (value, tail)) :
    tail.length ≤ input.length := by
  unfold numberTail at read
  split at read
  · rename_i rest
    cases scan : takeWhile digits rest with
    | mk fraction suffix =>
      simp only [scan] at read
      split at read
      · have eq := (Prod.mk.inj (Option.some.inj read)).2
        have le := scan_suffix_le digits rest
        rw [scan] at le
        change suffix.length ≤ rest.length at le
        simp only [List.length_cons]
        rw [← eq]
        omega
      · contradiction
  · dsimp at read
    split at read
    · have eq := (Prod.mk.inj (Option.some.inj read)).2
      simp [← eq]
    · contradiction

private theorem numberSign_suffix_le (input : List Char) :
    (numberSign input).2.length ≤ input.length := by
  unfold numberSign
  split <;> simp

/-- A successful Integer or Decimal prefix read consumes at least one octet. -/
theorem number_progress (input : List Char) (value : Bare) (tail : List Char)
    (read : number input = some (value, tail)) : tail.length < input.length := by
  cases sign : numberSign input with
  | mk negative core =>
    cases scan : takeWhile digits core with
    | mk whole suffix =>
      have coreLen := numberSign_suffix_le input
      rw [sign] at coreLen
      change core.length ≤ input.length at coreLen
      have parts := congrArg List.length (scan_reconstruct (takeWhile_sound digits core))
      rw [scan] at parts
      simp only [List.length_append] at parts
      change core.length = whole.length + suffix.length at parts
      unfold number at read
      rw [sign] at read
      simp only [scan] at read
      split at read
      · contradiction
      · rename_i nonempty
        have positive : 0 < whole.length := by
          cases whole <;> simp_all
        have suffixLen := numberTail_suffix_le _ _ _ _ _ read
        omega

private theorem parseDisplay_progress (input : List Char) (value : List UInt8) (tail : List Char)
    (read : parseDisplay input = some (value, tail)) : tail.length < input.length := by
  fun_induction parseDisplay input generalizing value tail <;>
    simp_all [Option.bind_eq_some_iff, Prod.exists, bind]
  case case2 a b rest ih =>
    obtain ⟨_, _, _, _, inside, parsed, _⟩ := read
    have progress := ih inside tail parsed
    omega
  case case5 c rest _ _ _ ih =>
    obtain ⟨inside, parsed, _⟩ := read
    have progress := ih inside tail parsed
    omega

/-- Every successful RFC Bare Item parse consumes input, leaving a strictly
    shorter suffix. This includes empty payloads inside delimiter pairs. -/
theorem bare_progress (input : List Char) (value : Bare) (tail : List Char)
    (read : bare input = some (value, tail)) : tail.length < input.length := by
  unfold bare at read
  split at read
  · dsimp at read
    simp only [Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨body, remaining, scan, _, rfl⟩ := read
    have size := parseString_size scan
    simp only [List.length_cons]
    omega
  · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨bytes, remaining, scan, _, _, _, rfl⟩ := read
    have size := parseDisplay_progress _ _ _ scan
    simp only [List.length_cons]
    omega
  · rename_i body
    split at read
    · rename_i encoded suffix shape
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at read
      obtain ⟨bytes, _, _, rfl⟩ := read
      have length (chars : List Char) :
          (takeWhile (· != ':') chars).2.length ≤ chars.length := scan_suffix_le _ chars
      have size := length body
      rw [shape] at size
      simp only [List.length_cons] at size ⊢
      omega
    · contradiction
  · simp only [Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨_, rfl⟩ := read
    simp only [List.length_cons]
    omega
  · simp only [Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨_, rfl⟩ := read
    simp only [List.length_cons]
    omega
  · simp only [bind, Option.bind_eq_some_iff] at read
    obtain ⟨⟨n, remaining⟩, scan, result⟩ := read
    split at result
    · rename_i _ _ _ kind
      rw [kind] at scan
      simp only [Option.some.injEq, Prod.mk.injEq] at result
      obtain ⟨_, rfl⟩ := result
      have size := number_progress _ _ _ scan
      simp only [List.length_cons]
      omega
    · contradiction
  · split at read
    · exact number_progress _ _ _ read
    · simp only [bind, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at read
      obtain ⟨word, remaining, scan, _, rfl⟩ := read
      exact word_progress scan
  · contradiction

end StructuredFields
