import CoreProofs.Lemmas.CountedBound

/-! # The chunks `chunks_exact` gives, and what `next` takes from them

`chunks_exact s k` cuts `s` into chunks of at most `k` items, as many as fit
in `s`, and a remainder shorter than `k`; `next` hands out the first chunk and
keeps the rest. Each fact is a lemma of its own, so `bound_saturate` adds
each where a run of these operations is in context. -/

open Aeneas Aeneas.Std Result

namespace CodecWork

theorem chunks_induction {T : Type} {P : core.slice.iter.ChunksExact T → Prop}
    (it : core.slice.iter.ChunksExact T)
    (step : ∀ it, (∀ rest, rest.chunks.length < it.chunks.length → P rest) → P it) : P it :=
  (measure (fun it : core.slice.iter.ChunksExact T => it.chunks.length)).wf.induction it step

theorem toChunksExact_spec {α : Type _} {n : Nat} (hn : 0 < n) :
    ∀ l : List α, (List.toChunksExact n hn l).1.length * n +
      (List.toChunksExact n hn l).2.length = l.length ∧
      (List.toChunksExact n hn l).2.length < n := by
  intro l
  generalize hm : l.length = m
  induction m using Nat.strong_induction_on generalizing l with
  | _ m ih =>
  rw [List.toChunksExact]
  split
  · simp only [List.length_nil, Nat.zero_mul]
    omega
  · rename_i hge
    have ih' := ih (l.drop n).length (by simp only [List.length_drop]; omega) (l.drop n) rfl
    generalize hp : List.toChunksExact n hn (List.drop n l) = p at ih' ⊢
    obtain ⟨c, r⟩ := p
    simp only [List.length_cons, List.length_drop] at ih' ⊢
    refine ⟨?_, ih'.2⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem chunks_exact_count {T : Type _} {s : Slice T} {k : Usize}
    {it : core.slice.iter.ChunksExact T} (h : core.slice.Slice.chunks_exact s k = ok it) :
    it.chunks.length * k.val + it.remainder.length = s.length := by
  unfold core.slice.Slice.chunks_exact at h
  split at h
  · rename_i hk
    simp only [ok.injEq] at h
    subst h
    simpa [Slice.length, Slice.from_val] using (toChunksExact_spec hk s.val).1
  · simp at h

theorem chunks_exact_remainder {T : Type _} {s : Slice T} {k : Usize}
    {it : core.slice.iter.ChunksExact T} (h : core.slice.Slice.chunks_exact s k = ok it) :
    it.remainder.length < k.val := by
  unfold core.slice.Slice.chunks_exact at h
  split at h
  · rename_i hk
    simp only [ok.injEq] at h
    subst h
    simpa [Slice.length, Slice.from_val] using (toChunksExact_spec hk s.val).2
  · simp at h

theorem chunks_exact_chunk {T : Type _} {s : Slice T} {k : Usize}
    {it : core.slice.iter.ChunksExact T} (h : core.slice.Slice.chunks_exact s k = ok it) :
    ∀ c ∈ it.chunks, c.length ≤ k.val := by
  unfold core.slice.Slice.chunks_exact at h
  split at h
  · rename_i hk
    simp only [ok.injEq] at h
    subst h
    intro c hc
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    simpa [Slice.length, Slice.from_val] using List.toChunksExact_chunk_length hk s.val c' hc'
  · simp at h

theorem chunks_next_count {T : Type _} {it it' : core.slice.iter.ChunksExact T} {c : Slice T}
    (h : core.slice.iter.IteratorChunksExact.next it = ok (some c, it')) :
    it'.chunks.length + 1 = it.chunks.length := by
  unfold core.slice.iter.IteratorChunksExact.next at h
  split at h
  · simp at h
  · rename_i chunk chunks heq
    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [heq]

theorem chunks_next_mem {T : Type _} {it it' : core.slice.iter.ChunksExact T} {c : Slice T}
    (h : core.slice.iter.IteratorChunksExact.next it = ok (some c, it')) : c ∈ it.chunks := by
  unfold core.slice.iter.IteratorChunksExact.next at h
  split at h
  · simp at h
  · rename_i chunk chunks heq
    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [heq]

theorem chunks_next_rest {T : Type _} {it it' : core.slice.iter.ChunksExact T} {c : Slice T}
    (h : core.slice.iter.IteratorChunksExact.next it = ok (some c, it')) :
    ∀ x ∈ it'.chunks, x ∈ it.chunks := by
  unfold core.slice.iter.IteratorChunksExact.next at h
  split at h
  · simp at h
  · rename_i chunk chunks heq
    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x hx
    simp [heq, hx]

end CodecWork
