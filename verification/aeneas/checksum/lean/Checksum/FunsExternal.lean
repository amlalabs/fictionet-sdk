-- The standard library function that Aeneas leaves to its user, defined here
-- by what it returns. Trusted, like Aeneas's own standard library models.
module
public import Aeneas
public import Checksum.Types
@[expose] public section
open Aeneas Aeneas.Std Result

/-- Every chunk `List.toChunksExact` makes has exactly `n` elements. -/
theorem List.toChunksExact_chunk_length_eq {α : Type _} {n : Nat} (hn : 0 < n) (l : List α) :
    ∀ c ∈ (List.toChunksExact n hn l).1, c.length = n := by
  rw [List.toChunksExact.eq_1]
  split
  · simp
  · next h =>
    simp only [List.mem_cons]
    rintro c (rfl | hc)
    · simp only [List.length_take]
      omega
    · exact List.toChunksExact_chunk_length_eq hn _ c hc
termination_by l.length
decreasing_by simp only [List.length_drop]; omega

/-- `List.toChunksExact` makes no more chunks than there are elements. -/
theorem List.toChunksExact_count_le {α : Type _} {n : Nat} (hn : 0 < n) (l : List α) :
    (List.toChunksExact n hn l).1.length ≤ l.length := by
  rw [List.toChunksExact.eq_1]
  split
  · simp
  · next h =>
    have := List.toChunksExact_count_le hn (l.drop n)
    simp only [List.length_cons, List.length_drop] at this ⊢
    omega
termination_by l.length
decreasing_by simp only [List.length_drop]; omega

/-- `<[T]>::as_chunks::<N>`: the slice's leading `N`-element arrays, in
order, and the fewer than `N` elements after them. Rust refuses `N` of zero
at compile time; here it fails. -/
@[rust_fun "core::slice::{[@T]}::as_chunks"]
def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result ((Slice (Array T N)) × (Slice T)) :=
  if hn : 0 < N.val then
    let arrays : List (Array T N) :=
      (List.toChunksExact N.val hn s.val).1.attach.map fun c =>
        Array.from c.1 (List.toChunksExact_chunk_length_eq hn s.val c.1 c.2)
    ok (Slice.from arrays (by
          have h1 := List.toChunksExact_count_le hn s.val
          have h2 := s.property
          simp only [arrays, List.length_map, List.length_attach]
          omega),
        Slice.from (List.toChunksExact N.val hn s.val).2 (by
          have h1 := List.toChunksExact_remainder_length hn s.val
          have h2 := s.property
          omega))
  else fail .panic
