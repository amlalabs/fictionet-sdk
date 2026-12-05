import FictionetLayerUdp
import Library

/-! # Effect of `Queue::pop`

`pop` takes the oldest entry: an empty queue stays as it is; the last entry
leaves the queue empty with its places at zero; otherwise the start moves
one entry place on, wrapping at the end. Either way no fragment of a
datagram is under way afterwards. The only proof that unfolds `Queue.pop`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

namespace UdpQueue

variable {M P : Type} (refM : core.convert.AsRef M (Slice Meta))

/-- The runs of `pop`. -/
inductive PopRun (q : Queue M P) : Queue M P → Prop
  /-- No entry: the queue stays. -/
  | empty (none : q.len = 0#usize) : PopRun q q
  /-- The last entry: the queue is left empty. -/
  | last {len' : Usize} (some : q.len ≠ 0#usize) (fewer : q.len - 1#usize = ok len')
      (zero : len' = 0#usize) :
      PopRun q { q with start := 0#usize, len := len', tail := 0#usize, fragment := none }
  /-- Another entry follows: the start moves one place on. -/
  | next {len' start1 start' : Usize} {met : Slice Meta} (some : q.len ≠ 0#usize)
      (fewer : q.len - 1#usize = ok len') (more : len' ≠ 0#usize)
      (metas : refM.as_ref q.meta = ok met) (step : q.start + 1#usize = ok start1)
      (wrap : wrap_slot start1 (Slice.len met) = ok start') :
      PopRun q { q with start := start', len := len', fragment := none }

/-- `pop`'s answers are its runs. -/
theorem pop_effect (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (q q' : Queue M P) :
    Queue.pop refM mutM refP mutP q = ok q' ↔ PopRun refM q q' := by
  constructor
  · intro h
    unfold Queue.pop at h
    by_cases h0 : q.len = 0#usize
    · simp only [h0, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .empty h0
    · simp only [h0, ↓reduceIte] at h
      obtain ⟨len', hsub, h⟩ := Library.bind_ok_inv h
      by_cases h1 : len' = 0#usize
      · simp only [h1, ↓reduceIte, Result.ok.injEq] at h
        subst h h1
        exact .last h0 hsub rfl
      · simp only [h1, ↓reduceIte] at h
        obtain ⟨met, hm, h⟩ := Library.bind_ok_inv h
        obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h
        obtain ⟨st, hst, h⟩ := Library.bind_ok_inv h
        simp only [Result.ok.injEq] at h
        subst h
        exact .next h0 hsub h1 hm hi1 hst
  · intro h
    unfold Queue.pop
    rcases h with h0 | ⟨h0, hsub, h1⟩ | ⟨h0, hsub, h1, hm, hi1, hst⟩
    · simp [h0]
    · subst h1
      simp [h0, hsub]
    · simp [h0, hsub, h1, hm, hi1, hst]

end UdpQueue
