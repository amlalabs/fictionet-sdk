module
public import LayerJoin.ChainResolution
public import LayerJoin.Pair
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_deferred
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_prepare
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_waiting_for_v6
@[expose] public section

/-! # `JoinResolution` with a chain or a pair as the upper part

* A chain as the upper part (`JoinResolution.chainUpper`): `Chain::failed_v6`
  and `Chain::waiting_for_v6` keep the trait defaults (`chain_failed`,
  `chain_waiting`), so the join asks only the lower part's two facts.
* A pair as the upper part over a lower part that answers no resolution
  (`JoinResolution.pairUpper`): `Pair::failed_v6` gives the failure the lower
  part handed up to both layers (`pair_failed_v6`), each taking it as its own
  `failed_v6` does, with that `take_failed_v6` receipt; with
  no resolution answered no output waits on one.
* A pair as the upper part over a lower part that may answer a resolution
  (`JoinResolution.pairUpperResolving`): `Pair::waiting_for_v6` and
  `Pair::deferred` go to the layer whose turn it is, which is the layer whose
  `prepare` offered the output (`pair_prepare_turn`), so each layer's own
  waiting fact is all the pair asks besides the failure. -/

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
  failed := fun {_ _ _ _ _ now} t _ _ _ i =>
    ⟨_, (chain_failed (tells := tells) (learns := learns) now t i).1,
      (chain_failed (tells := tells) (learns := learns) now t i).2⟩
  resolving := resolving
  waiting := fun t _ _ e i _ _ _ => chain_waiting (tells := tells) (learns := learns) t e i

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
    (fA : ∀ {l l' g a h} (now t : U64), I₁ l g →
      lo.LayerInst.take_failed_v6 l = ok (some t, l') → okT now → IA a h → ∃ a',
      la.LayerInst.failed_v6 a now t = ok a' ∧ IA a' (h ++ [.failed t.val]))
    (fB : ∀ {l l' g b h} (now t : U64), I₁ l g →
      lo.LayerInst.take_failed_v6 l = ok (some t, l') → okT now → IB b h → ∃ b',
      lb.LayerInst.failed_v6 b now t = ok b' ∧ IB b' (h ++ [.failed t.val])) :
    JoinResolution lo (pairT num lb la) I₁ (PairInv num IA IB) okT where
  takeFailed := takeFailed
  failed := fun {_ _ _ _ _ now} t i₁ e ht i =>
    pair_failed_v6 t (fun now ht i => fA now t i₁ e ht i) (fun now ht i => fB now t i₁ e ht i)
      now ht i
  resolving := fun {l h} q i => ⟨none, l, noResolution l q, by simpa using i⟩
  waiting := fun {l _ _ _ _ _ _ _ _ hd} t _ e _ _ _ _ _ => by
    rw [noResolution l hd.requested] at e
    simp at e

/-- `Pair::prepare` offers an output only from the layer whose turn it then
is: the turn layer's own `prepare`, from the state the pair held, offered
it. -/
theorem pair_prepare_turn
    {u₀ u : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂} {now : U64} {hd}
    (ep : (pairT num lb la).LayerInst.prepare u₀ now = ok (some hd, u)) :
    (u.turn = .First ∧ la.LayerInst.prepare u₀.first now = ok (some hd, u.first)) ∨
      (u.turn = .Second ∧ lb.LayerInst.prepare u₀.second now = ok (some hd, u.second)) := by
  cases e₁ : la.LayerInst.prepare u₀.first now with
  | ret r₁ =>
    obtain ⟨o₁, t₁⟩ := r₁
    cases e₂ : lb.LayerInst.prepare u₀.second now with
    | ret r₂ =>
      obtain ⟨o₂, t₂⟩ := r₂
      cases ht : u₀.turn <;> cases o₁ <;> cases o₂ <;>
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
          ht, e₁, e₂] at ep <;> obtain ⟨rfl, rfl⟩ := ep <;> simp_all
    | vis _ _ =>
      cases ht : u₀.turn <;> cases o₁ <;>
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
          ht, e₁, e₂] at ep
      obtain ⟨rfl, rfl⟩ := ep
      simp_all
    | div =>
      cases ht : u₀.turn <;> cases o₁ <;>
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
          ht, e₁, e₂] at ep
      obtain ⟨rfl, rfl⟩ := ep
      simp_all
  | vis _ _ =>
    cases e₂ : lb.LayerInst.prepare u₀.second now with
    | ret r₂ =>
      obtain ⟨o₂, t₂⟩ := r₂
      cases ht : u₀.turn <;> cases o₂ <;>
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
          ht, e₁, e₂] at ep
      obtain ⟨rfl, rfl⟩ := ep
      simp_all
    | vis _ _ =>
      cases ht : u₀.turn <;>
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
          ht, e₁, e₂] at ep
    | div =>
      cases ht : u₀.turn <;>
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
          ht, e₁, e₂] at ep
  | div =>
    cases e₂ : lb.LayerInst.prepare u₀.second now with
    | ret r₂ =>
      obtain ⟨o₂, t₂⟩ := r₂
      cases ht : u₀.turn <;> cases o₂ <;>
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
          ht, e₁, e₂] at ep
      obtain ⟨rfl, rfl⟩ := ep
      simp_all
    | vis _ _ =>
      cases ht : u₀.turn <;>
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
          ht, e₁, e₂] at ep
    | div =>
      cases ht : u₀.turn <;>
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
          ht, e₁, e₂] at ep

/-- A join whose upper part is `Pair la lb` over a lower part that may
answer a resolution: `Pair::waiting_for_v6` and `Pair::deferred` both go to
the layer whose turn it is, the one whose `prepare` offered the output
(`pair_prepare_turn`), so the pair asks each layer to record the output it
offered as waiting on the resolution the lower part answered for that
output's own request and then defer it (`wA`, `wB`), besides
taking a failure as its own `failed_v6` does. -/
theorem JoinResolution.pairUpperResolving
    (takeFailed : ∀ {l h}, I₁ l h → ∃ o l',
      lo.LayerInst.take_failed_v6 l = ok (o, l') ∧
        I₁ l' (h ++ o.toList.map fun t => Ev.failedUp t.val))
    (resolving : ∀ {l h} (q : Rd), I₁ l h → ∃ o l',
      lo.LayerInst.resolving_v6 l q = ok (o, l') ∧
        I₁ l' (h ++ o.toList.map fun t => Ev.resolving t.val))
    (fA : ∀ {l l' g a h} (now t : U64), I₁ l g →
      lo.LayerInst.take_failed_v6 l = ok (some t, l') → okT now → IA a h → ∃ a',
      la.LayerInst.failed_v6 a now t = ok a' ∧ IA a' (h ++ [.failed t.val]))
    (fB : ∀ {l l' g b h} (now t : U64), I₁ l g →
      lo.LayerInst.take_failed_v6 l = ok (some t, l') → okT now → IB b h → ∃ b',
      lb.LayerInst.failed_v6 b now t = ok b' ∧ IB b' (h ++ [.failed t.val]))
    (wA : ∀ {l l' g a₀ h₀ a h a' now hd} (t : U64), I₁ l g →
      lo.LayerInst.resolving_v6 l hd.requested = ok (some t, l') → IA a₀ h₀ →
      la.LayerInst.prepare a₀ now = ok (some hd, a) → IA a h →
      la.LayerInst.deferred a now = ok a' → ∃ w d,
        la.LayerInst.waiting_for_v6 a t = ok w ∧ la.LayerInst.deferred w now = ok d ∧
        IA d (h ++ [Ev.waiting t.val, Ev.deferred (callTime now)]))
    (wB : ∀ {l l' g b₀ h₀ b h b' now hd} (t : U64), I₁ l g →
      lo.LayerInst.resolving_v6 l hd.requested = ok (some t, l') → IB b₀ h₀ →
      lb.LayerInst.prepare b₀ now = ok (some hd, b) → IB b h →
      lb.LayerInst.deferred b now = ok b' → ∃ w d,
        lb.LayerInst.waiting_for_v6 b t = ok w ∧ lb.LayerInst.deferred w now = ok d ∧
        IB d (h ++ [Ev.waiting t.val, Ev.deferred (callTime now)])) :
    JoinResolution lo (pairT num lb la) I₁ (PairInv num IA IB) okT where
  takeFailed := takeFailed
  failed := fun {_ _ _ _ _ now} t i₁ e ht i =>
    pair_failed_v6 t (fun now ht i => fA now t i₁ e ht i) (fun now ht i => fB now t i₁ e ht i)
      now ht i
  resolving := resolving
  waiting := by
    intro l l' h u u' k now u₀ k₀ hd t i₁ er ed _ i₀ ep i
    obtain ⟨h₁, h₂, ia, ib, mg⟩ := i
    obtain ⟨g₁, g₂, ia₀, ib₀, -⟩ := i₀
    rcases pair_prepare_turn ep with ⟨ht, ep'⟩ | ⟨ht, ep'⟩
    · obtain ⟨a', ea, -⟩ : ∃ a', la.LayerInst.deferred u.first now = ok a' ∧ True := by
        revert ed
        cases e : la.LayerInst.deferred u.first now <;>
          simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred,
            ht, e]
      obtain ⟨w, d, ew, ed', id⟩ := wA t i₁ er ia₀ ep' ia ea
      refine ⟨{ u with first := w }, { u with first := d, turn := .Second }, ?_, ?_,
        _, h₂, id, ib, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6,
          ht, ew]
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred,
          ht, ed']
      · simpa [Ev.lift] using
          Merge.first [Ev.waiting t.val, Ev.deferred (callTime now)] mg (by simp)
    · obtain ⟨b', eb, -⟩ : ∃ b', lb.LayerInst.deferred u.second now = ok b' ∧ True := by
        revert ed
        cases e : lb.LayerInst.deferred u.second now <;>
          simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred,
            ht, e]
      obtain ⟨w, d, ew, ed', id⟩ := wB t i₁ er ib₀ ep' ib eb
      refine ⟨{ u with second := w }, { u with second := d, turn := .First }, ?_, ?_,
        h₁, _, ia, id, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6,
          ht, ew]
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred,
          ht, ed']
      · simpa [Ev.lift] using
          Merge.second [Ev.waiting t.val, Ev.deferred (callTime now)] mg (by simp)

end PairUpper

end Calls
end Machines

#print axioms Machines.Calls.JoinResolution.chainUpper
#print axioms Machines.Calls.JoinResolution.pairUpper
#print axioms Machines.Calls.JoinResolution.pairUpperResolving
