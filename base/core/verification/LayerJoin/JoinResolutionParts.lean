module
public import LayerJoin.ChainResolution
public import LayerJoin.Pair
@[expose] public section

/-! # `JoinResolution` with a chain or a pair as the upper part

* A chain as the upper part (`JoinResolution.chainUpper`): `Chain::failed_v6`
  and `Chain::waiting_for_v6` keep the trait defaults (`chain_failed`,
  `chain_waiting`), so the join asks only the lower part's two facts.
* A pair as the upper part over a lower part that answers no resolution
  (`JoinResolution.pairUpper`): `Pair::failed_v6` gives the failure to both
  layers (`pair_failed_v6`), each taking it as its own `failed_v6` does; with
  no resolution answered no output waits on one. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section ChainUpper

variable {L₀ L U Bl₀ Bl Ab Ab' Rq₀ Rq Rq' Rd₀ Rd Rf₀ Rf Ur₀ Ur Ur' Q₀ A₀ Q A Q' A' N K₀ KL KU : Type}
  {lo₀ : layer.Takes L₀ Bl₀ Bl Rf₀ Rf Rd Rd₀ N K₀}
  {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {I₀ : L₀ → List (Ev Bl₀ Bl Rd Rf Rd₀ Rf₀ Q₀ A₀ N) → Prop}
  {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop} {okT : U64 → Prop}
  {Lesson : Type} {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}

/-- A join whose upper part is `Chain lo up`: the lower part's facts are all
it asks. -/
theorem JoinResolution.chainUpper
    (takeFailed : ∀ {l h}, I₀ l h → ∃ o l',
      lo₀.LayerInst.take_failed_v6 l = ok (o, l') ∧
        I₀ l' (h ++ o.toList.map fun t => Ev.failedUp t.val))
    (resolving : ∀ {l h} (q : Rd), I₀ l h → ∃ o l',
      lo₀.LayerInst.resolving_v6 l q = ok (o, l') ∧
        I₀ l' (h ++ o.toList.map fun t => Ev.resolving t.val)) :
    JoinResolution lo₀ (chainT up lo tells learns) I₀ (ChainInv lo up I₁ I₂) okT where
  takeFailed := takeFailed
  failed := fun {_ _ now} t _ i =>
    ⟨_, (chain_failed (tells := tells) (learns := learns) now t i).1,
      (chain_failed (tells := tells) (learns := learns) now t i).2⟩
  resolving := resolving
  waiting := fun _ t _ _ e i => chain_waiting (tells := tells) (learns := learns) t e i

end ChainUpper

section PairUpper

variable {L A B Bl₀ Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N KA KB KL Rf₀ Rd₀ Q A' : Type}
  {lo : layer.Takes L Bl₀ Bl Rf₀ (layer.PairRefusal Bl Rf) Rd Rd₀ N KL}
  {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {num : layer.Routed Bl}
  {I₁ : L → List (Ev Bl₀ Bl Rd (layer.PairRefusal Bl Rf) Rd₀ Rf₀ Q A' N) → Prop}
  {IA : A → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → Prop}
  {IB : B → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop} {okT : U64 → Prop}

/-- A join whose upper part is `Pair la lb` over a lower part that answers
no resolution: each layer of the pair taking a failure as its own
`failed_v6` does is all the pair asks. -/
theorem JoinResolution.pairUpper
    (takeFailed : ∀ {l h}, I₁ l h → ∃ o l',
      lo.LayerInst.take_failed_v6 l = ok (o, l') ∧
        I₁ l' (h ++ o.toList.map fun t => Ev.failedUp t.val))
    (noResolution : ∀ l q, lo.LayerInst.resolving_v6 l q = ok (none, l))
    (fA : ∀ {a h} (now t : U64), okT now → IA a h → ∃ a',
      la.LayerInst.failed_v6 a now t = ok a' ∧ IA a' (h ++ [.failed t.val]))
    (fB : ∀ {b h} (now t : U64), okT now → IB b h → ∃ b',
      lb.LayerInst.failed_v6 b now t = ok b' ∧ IB b' (h ++ [.failed t.val])) :
    JoinResolution lo (pairT num lb la) I₁ (PairInv num IA IB) okT where
  takeFailed := takeFailed
  failed := fun {_ _ now} t ht i => pair_failed_v6 fA fB now t ht i
  resolving := fun {l h} q i => ⟨none, l, noResolution l q, by simpa using i⟩
  waiting := fun {l _ _ _ _ _ _} q t _ e _ _ => by
    rw [noResolution l q] at e
    simp at e

end PairUpper

end Calls
end Machines

#print axioms Machines.Calls.JoinResolution.chainUpper
#print axioms Machines.Calls.JoinResolution.pairUpper
