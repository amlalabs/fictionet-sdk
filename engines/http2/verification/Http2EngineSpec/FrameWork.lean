import Http2EngineSpec

namespace Http2Spec.Interface.FrameWork

/-- Every continuation produced by the writer corresponds to one fragment. -/
theorem continuations_length (id : Nat) (chunks : List Bytes) :
    (continuations id chunks).length = chunks.length := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
    cases rest with
    | nil => rfl
    | cons next tail => simpa only [continuations, List.length_cons] using congrArg Nat.succ ih

theorem nonempty_chunks_bound (chunks : List Bytes)
    (nonempty : ∀ chunk ∈ chunks, chunk ≠ []) :
    chunks.length ≤ chunks.flatten.length := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
    have positive : 0 < chunk.length := by
      have present := nonempty chunk (by simp)
      cases chunk <;> simp_all
    have tail := ih (fun next member => nonempty next (by simp [member]))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- The actual writer relation permits at most one framing event per block
    octet, plus its mandatory HEADERS or PUSH_PROMISE. Empty blocks still
    have one initial frame; an empty-CONTINUATION flood is not a writer step. -/
theorem block_frames_bound (transmission : Transmission) (block : Bytes) (frames : List Frame)
    (written : BlockFrames transmission block frames) : frames.length ≤ block.length + 1 := by
  cases transmission with
  | closeTransport => exact False.elim written
  | frame _ => exact False.elim written
  | headers id last fields =>
    obtain ⟨first, rest, padding, priority, same, _, _, nonempty, rfl⟩ := written
    have count := nonempty_chunks_bound rest nonempty
    simp only [List.length_cons, continuations_length, same, List.length_append]
    omega
  | pushPromise id promised fields =>
    obtain ⟨first, rest, padding, same, _, nonempty, rfl⟩ := written
    have count := nonempty_chunks_bound rest nonempty
    simp only [List.length_cons, continuations_length, same, List.length_append]
    omega

#print axioms continuations_length
#print axioms block_frames_bound

end Http2Spec.Interface.FrameWork
