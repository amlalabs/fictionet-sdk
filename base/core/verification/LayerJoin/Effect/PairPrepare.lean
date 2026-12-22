module
public import FictionetCore
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_prepare
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a pair's `prepare`

`PairPrepare`: every run of `Pair::prepare`. The only proof that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {A B Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf N KA KB : Type}
  {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {num : layer.Routed Bl}

/-- The runs of a pair's `prepare`: the layer whose turn it is goes first, and
the turn is then the one that offers. -/
inductive PairPrepare (la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA)
    (lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB)
    (s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) (now : U64) :
    Option (layer.Header Rd) →
      layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂ → Prop
  /-- Neither layer has output; the turn stays. -/
  | nothing {a : A} {b : B} (first : la.LayerInst.prepare s.first now = ok (none, a))
      (second : lb.LayerInst.prepare s.second now = ok (none, b)) :
      PairPrepare la lb s now none { s with first := a, second := b }
  /-- The first layer, in its turn. -/
  | first {hd : layer.Header Rd} {a : A} (turn : s.turn = .First)
      (offer : la.LayerInst.prepare s.first now = ok (some hd, a)) :
      PairPrepare la lb s now (some hd) { s with first := a, turn := .First }
  /-- The first layer, the second having nothing in its turn. -/
  | first_instead {hd : layer.Header Rd} {a : A} {b : B} (turn : s.turn = .Second)
      (idle : lb.LayerInst.prepare s.second now = ok (none, b))
      (offer : la.LayerInst.prepare s.first now = ok (some hd, a)) :
      PairPrepare la lb s now (some hd) { s with first := a, second := b, turn := .First }
  /-- The second layer, in its turn. -/
  | second {hd : layer.Header Rd} {b : B} (turn : s.turn = .Second)
      (offer : lb.LayerInst.prepare s.second now = ok (some hd, b)) :
      PairPrepare la lb s now (some hd) { s with second := b, turn := .Second }
  /-- The second layer, the first having nothing in its turn. -/
  | second_instead {hd : layer.Header Rd} {a : A} {b : B} (turn : s.turn = .First)
      (idle : la.LayerInst.prepare s.first now = ok (none, a))
      (offer : lb.LayerInst.prepare s.second now = ok (some hd, b)) :
      PairPrepare la lb s now (some hd) { s with first := a, second := b, turn := .Second }

/-- A pair's `prepare` answers its runs. -/
theorem pair_prepare_effect {s s' : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {now : U64} {o : Option (layer.Header Rd)} :
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare
        lb lb.LayerInst la num s now = ok (o, s') ↔ PairPrepare la lb s now o s' := by
  constructor
  · intro run
    simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare] at run
    cases turn : s.turn with
    | First =>
      simp only [turn, bind_ok, uncurry_apply_pair, ↓reduceIte] at run
      obtain ⟨⟨o₁, a⟩, first, run⟩ := Counted.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases o₁ with
      | some hd => cases Result.ok_injective run; exact .first turn first
      | none =>
        obtain ⟨⟨o₂, b⟩, second, run⟩ := Counted.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        cases o₂ with
        | some hd => cases Result.ok_injective run; exact .second_instead turn first second
        | none => cases Result.ok_injective run; rw [← turn]; exact .nothing first second
    | Second =>
      simp only [turn, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨⟨o₂, b⟩, second, run⟩ := Counted.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases o₂ with
      | some hd => cases Result.ok_injective run; exact .second turn second
      | none =>
        obtain ⟨⟨o₁, a⟩, first, run⟩ := Counted.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        cases o₁ with
        | some hd => cases Result.ok_injective run; exact .first_instead turn second first
        | none => cases Result.ok_injective run; rw [← turn]; exact .nothing first second
  · intro run
    simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare]
    cases run with
    | nothing first second => cases turn : s.turn <;> simp [first, second]
    | first turn offer => simp [turn, offer]
    | first_instead turn idle offer => simp [turn, idle, offer]
    | second turn offer => simp [turn, offer]
    | second_instead turn idle offer => simp [turn, idle, offer]

end Calls
end Machines
