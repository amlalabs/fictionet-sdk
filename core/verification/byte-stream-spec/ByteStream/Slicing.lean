module

public import ByteStream.Transfer

@[expose] public section

/-!
Splitting an owned range for a neighbor's segment limit. Both views keep
the full allocation charge. The buffer world supplies shared ownership
of immutable storage; these list projections do not implement a copy.
-/

namespace ByteStream.Transfer

def remainder (span : Range α) (bytes : List α) : Option (Range α) :=
  if bytes.isEmpty then none else some { span with bytes := bytes }

def cut (limit : Nat) (span : Range α) : Option (Range α × Option (Range α)) :=
  if 0 < limit ∧ span.bytes ≠ [] then
    some (⟨span.bytes.take limit, span.backing⟩,
      remainder span (span.bytes.drop limit))
  else none

def remainingBytes (rest : Option (Range α)) : List α :=
  (rest.map Range.bytes).getD []

theorem remainder_bytes (span : Range α) (bytes : List α) :
    remainingBytes (remainder span bytes) = bytes := by
  cases bytes <;> simp [remainder, remainingBytes]

theorem remainder_fits {limits : Ownership.Limits} {span : Range α} {bytes : List α}
    (fits : span.footprint.Fits limits) (shorter : bytes.length ≤ span.bytes.length) :
    ∀ tail, remainder span bytes = some tail → tail.footprint.Fits limits := by
  intro tail same
  unfold remainder at same
  split at same
  · contradiction
  · rename_i nonempty
    cases same
    change 0 < bytes.length ∧ bytes.length ≤ limits.segment ∧ span.backing ≤ limits.backing
    exact ⟨by cases bytes <;> simp_all, Nat.le_trans shorter fits.2.1, fits.2.2⟩

theorem remainder_backing {span tail : Range α} {bytes : List α}
    (same : remainder span bytes = some tail) : tail.backing = span.backing := by
  unfold remainder at same
  split at same
  · contradiction
  · cases same; rfl

theorem cut_exists {limit : Nat} {span : Range α}
    (positive : 0 < limit) (nonempty : span.bytes ≠ []) :
    ∃ front rest, cut limit span = some (front, rest) :=
  ⟨⟨span.bytes.take limit, span.backing⟩, remainder span (span.bytes.drop limit),
    by simp [cut, positive, nonempty]⟩

theorem cut_conserves {limit : Nat} {span front : Range α} {rest : Option (Range α)}
    (taken : cut limit span = some (front, rest)) :
    front.bytes ++ remainingBytes rest = span.bytes := by
  unfold cut at taken
  split at taken
  · cases taken
    rw [remainder_bytes, List.take_append_drop]
  · contradiction

theorem cut_bounds {limit : Nat} {span front : Range α} {rest : Option (Range α)}
    (taken : cut limit span = some (front, rest)) :
    0 < front.bytes.length ∧ front.bytes.length ≤ limit ∧
      front.backing = span.backing ∧
      remainingBytes rest = span.bytes.drop limit ∧
      ∀ tail, rest = some tail → tail.backing = span.backing := by
  unfold cut at taken
  split at taken
  · rename_i ready
    cases taken
    have length : 0 < span.bytes.length := List.length_pos_iff.mpr ready.2
    refine ⟨by simp only [List.length_take]; omega, List.length_take_le ..,
      rfl, remainder_bytes _ _, ?_⟩
    intro tail same
    unfold remainder at same
    split at same
    · contradiction
    · cases same; rfl
  · contradiction

theorem cut_fits {limits : Ownership.Limits} {span front : Range α}
    {rest : Option (Range α)} (backing : span.backing ≤ limits.backing)
    (taken : cut limits.segment span = some (front, rest)) :
    front.footprint.Fits limits := by
  rcases cut_bounds taken with ⟨positive, size, same, _⟩
  exact ⟨positive, size, by simpa only [Range.footprint, same] using backing⟩

theorem cut_shortens {limit : Nat} {span front : Range α} {rest : Option (Range α)}
    (taken : cut limit span = some (front, rest)) :
    (remainingBytes rest).length < span.bytes.length := by
  have conserved := congrArg List.length (cut_conserves taken)
  have positive := (cut_bounds taken).1
  simp only [List.length_append] at conserved
  omega

/-- A full-size segment is produced unless this is the final suffix. -/
theorem cut_length {limit : Nat} {span front : Range α} {rest : Option (Range α)}
    (taken : cut limit span = some (front, rest)) :
    front.bytes.length = min limit span.bytes.length := by
  unfold cut at taken
  split at taken
  · cases taken; exact List.length_take
  · contradiction

#print axioms cut_conserves
#print axioms cut_bounds
#print axioms cut_fits
#print axioms cut_shortens

end ByteStream.Transfer
