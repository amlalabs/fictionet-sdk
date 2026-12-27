import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::mirror_cut`, the one place proofs read it

`mirror_cut` walks the record rows held before it started, carrying the
server: each row a new zone at `origin` in CLASS `class`, inside zone `outer`
if any, takes a copy of (`shares_cut`) is pushed again with zone `z` (`push_row`).
`mirror_cut_effect` states the walk as a `Fold` whose index steps are
`MirrorCut.Step`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What record row `i` does to the server. -/
inductive MirrorCut.Step (z : Usize) (origin : Slice U8) («class» : U16) (outer : Option Usize) (i : Usize) :
    responder.Server M Z R B O S X → responder.Server M Z R B O S X → Prop
  | pass {s : responder.Server M Z R B O S X}
      (shares : responder.store.Server.shares_cut MI s i origin «class» outer = ok false) :
      MirrorCut.Step z origin «class» outer i s s
  | copy {s s' : responder.Server M Z R B O S X} {row : responder.RecordRow}
      (shares : responder.store.Server.shares_cut MI s i origin «class» outer = ok true)
      (read : responder.store.Server.record MI s i = ok row)
      (push : responder.store.Server.push_row MI s { row with zone := z } = ok s') :
      MirrorCut.Step z origin «class» outer i s s'

/-- The walk of `mirror_cut` over the first `before` rows from row `i`. -/
def MirrorCut (z : Usize) (origin : Slice U8) («class» : U16) (outer : Option Usize) (before : Usize) :
    Usize → responder.Server M Z R B O S X → responder.Server M Z R B O S X → Prop :=
  Fold before.val (MirrorCut.Step MI z origin «class» outer) id

private theorem mirror_cut_step (z : Usize) (origin : Slice U8) («class» : U16) (outer : Option Usize)
    (before : Usize) (i : Usize) (s v : responder.Server M Z R B O S X) (hi : i.val < before.val) :
    responder.store.Server.mirror_cut_loop MI s z origin «class» outer before i = ok v ↔
      ∃ s', ∃ i1 : Usize, FoldPast (MirrorCut.Step MI z origin «class» outer) i s s' i1 (
        responder.store.Server.mirror_cut_loop MI s' z origin «class» outer before i1 = ok v) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i before hi
  have hlt : i < before := by scalar_tac
  rw [responder.store.Server.mirror_cut_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    obtain ⟨s1, hs, h⟩ := bind_ok_iff.mp h
    rw [hi1, bind_ok] at h
    refine ⟨s1, i1, { step := ?_, succ := hi1v, rest := h }⟩
    cases b
    · rw [ite_no Bool.false_ne_true] at hs
      rw [← DnsEffect.Lib.ok_inj hs]
      exact .pass hb
    · rw [ite_yes rfl] at hs
      obtain ⟨row, hrow, hs⟩ := bind_ok_iff.mp hs
      exact .copy hb hrow hs
  · rintro ⟨s', j, hpast⟩
    have he : j = i1 := usize_eq (hpast.succ.trans hi1v.symm)
    subst he
    cases hpast.step with
    | pass hb => simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte, hi1, hpast.rest]
    | copy hb hrow hs => simp only [hb, bind_ok, ↓reduceIte, hrow, hs, hi1, hpast.rest]

private theorem mirror_cut_stop (z : Usize) (origin : Slice U8) («class» : U16) (outer : Option Usize)
    (before : Usize) (i : Usize) (s : responder.Server M Z R B O S X) (hi : before.val ≤ i.val) :
    responder.store.Server.mirror_cut_loop MI s z origin «class» outer before i = ok s := by
  rw [responder.store.Server.mirror_cut_loop]
  have : ¬ i < before := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::mirror_cut`: its walk from row 0 over the rows held
when it started. -/
theorem mirror_cut_effect (s : responder.Server M Z R B O S X) (z : Usize) (origin : Slice U8)
    («class» : U16) (outer : Option Usize) (s' : responder.Server M Z R B O S X) :
    responder.store.Server.mirror_cut MI s z origin «class» outer = ok s' ↔
      MirrorCut MI z origin «class» outer s.records_len 0#usize s s' :=
  fold_effect _ _ _
    (fun t i => responder.store.Server.mirror_cut_loop MI t z origin «class» outer s.records_len i)
    (fun i t v hi => mirror_cut_step MI z origin «class» outer s.records_len i t v hi)
    (fun i t hi => mirror_cut_stop MI z origin «class» outer s.records_len i t hi) s 0#usize s'

end DnsEffect.Responder.Store
