import FictionetLayerTcp.Groups.flight_count_non_empty_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `flight::count_non_empty`, the one place proofs read it

Counts the elements of `parts` with `part.start < part.end`.

`flight_count_non_empty_effect` states a run via `Loop.LoopFold`. This is the
only file that unfolds `flight.count_non_empty` and
`flight.count_non_empty_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One step of `count_non_empty_loop` at index `i`. -/
inductive CountNonEmptyStep (parts : Slice flight.PacketRun) : Usize → Usize → Usize → Prop
  | inc {i count count1 : Usize} {pr : flight.PacketRun}
      (read_ok : Slice.index_usize parts i = ok pr)
      (non_empty : pr.start < pr.end)
      (add_ok : count + 1#usize = ok count1) :
      CountNonEmptyStep parts i count count1
  | skip {i count : Usize} {pr : flight.PacketRun}
      (read_ok : Slice.index_usize parts i = ok pr)
      (empty : ¬ pr.start < pr.end) :
      CountNonEmptyStep parts i count count

private theorem count_non_empty_loop_iff (parts : Slice flight.PacketRun) :
    ∀ start count out,
      flight.count_non_empty_loop parts count start = ok out ↔
        Loop.LoopFold (Slice.len parts) (CountNonEmptyStep parts) start count out := by
  apply Loop.loopFold_iff (fun count i => flight.count_non_empty_loop parts count i)
    (Slice.len parts) (CountNonEmptyStep parts)
  · intro count i out hge
    have hlt : ¬ i < Slice.len parts := hge
    conv_lhs => unfold flight.count_non_empty_loop
    simp only [hlt, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro count i i1 out hlt hi1
    have hi : i < Slice.len parts := hlt
    constructor
    · intro h
      conv_lhs at h => unfold flight.count_non_empty_loop
      simp only [hi, ↓reduceIte] at h
      obtain ⟨pr, hread, h⟩ := Library.bind_ok_inv h
      obtain ⟨count1, hcnt, h⟩ := Library.bind_ok_inv h
      obtain ⟨i1', hi1', hk⟩ := Library.bind_ok_inv h
      rw [hi1, Result.ok.injEq] at hi1'; subst hi1'
      have hst : CountNonEmptyStep parts i count count1 := by
        by_cases hne : pr.start < pr.end
        · simp only [hne, ↓reduceIte] at hcnt
          exact .inc hread hne hcnt
        · simp only [hne, ↓reduceIte] at hcnt
          cases Library.ok_inj hcnt
          exact .skip hread hne
      exact ⟨count1, hst, hk⟩
    · rintro ⟨count1, hst, hk⟩
      conv_lhs => unfold flight.count_non_empty_loop
      simp only [hi, ↓reduceIte]
      match hst with
      | .inc (read_ok := hread) (non_empty := hne) (add_ok := hadd) =>
        simp only [hread, bind_ok, hne, ↓reduceIte, hadd, hi1, hk]
      | .skip (read_ok := hread) (empty := hemp) =>
        simp only [hread, bind_ok, hemp, ↓reduceIte, hi1, hk]

/-- The effect lemma of `flight::count_non_empty`, the only proof that unfolds it. -/
theorem flight_count_non_empty_effect (parts : Slice flight.PacketRun) (out : Usize) :
    flight.count_non_empty parts = ok out ↔
      Loop.LoopFold (Slice.len parts) (CountNonEmptyStep parts) 0#usize 0#usize out := by
  unfold flight.count_non_empty
  exact count_non_empty_loop_iff parts 0#usize 0#usize out

end TcpEffect
