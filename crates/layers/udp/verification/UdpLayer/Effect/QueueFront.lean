import FictionetLayerUdp
import Library

/-! # Effect of `Queue::front`

`front` reads the oldest entry: none when the queue is empty, otherwise the
entry at the queue's start place. `front_effect` states a run as `FrontRun`.
It is the only proof that unfolds `Queue.front`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type} (refM : core.convert.AsRef M (Slice Meta))

/-- The runs of `front`. -/
inductive FrontRun (q : Queue M P) : Option Meta → Prop
  /-- No entry. -/
  | empty (empty : q.len = 0#usize) : FrontRun q none
  /-- The entry at the start place. -/
  | entry {met : Slice Meta} {m : Meta} (nonempty : q.len ≠ 0#usize)
      (metas : refM.as_ref q.meta = ok met) (index : Slice.index_usize met q.start = ok m) :
      FrontRun q (some m)

/-- `front`'s answers are its runs. -/
theorem front_effect (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (o : Option Meta) :
    Queue.front refM mutM refP mutP q = ok o ↔ FrontRun refM q o := by
  constructor
  · intro h
    unfold Queue.front at h
    by_cases h0 : q.len = 0#usize
    · simp only [h0, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .empty h0
    · simp only [h0, ↓reduceIte] at h
      obtain ⟨met, metas, h⟩ := Library.bind_ok_inv h
      obtain ⟨m, index, h⟩ := Library.bind_ok_inv h
      simp only [Result.ok.injEq] at h
      subst h
      exact .entry h0 metas index
  · intro run
    unfold Queue.front
    cases run with
    | empty h0 => simp only [h0, ↓reduceIte]
    | entry h0 metas index => simp only [h0, metas, index, bind_ok, ↓reduceIte]

end UdpQueue
