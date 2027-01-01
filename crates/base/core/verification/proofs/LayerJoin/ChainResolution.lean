module
public import LayerJoin.ChainIngress
public import LayerJoin.Effect.LayerDefaults
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_resolving_v6
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_take_failed_v6
import all FictionetCore.Groups.layer_Layer_waiting_for_v6_default
@[expose] public section

/-!
# A chain's IPv6 address resolution calls

A chain as a part of a larger join answers the four calls of
`JoinResolution` with the native `Chain` code of `crates/base/core/src/layer.rs`:

* `take_failed_v6` is its upper part's (`chain_take_failed`): what the chain
  hands up as failed, its upper part handed up.
* `resolving_v6` asks its upper part's `header` for the request; when the
  upper part sends now, the lower part answers for the unit it hands down,
  and when the upper part waits, the upper part answers
  (`chain_resolving`).
* `failed_v6` and `waiting_for_v6` keep the trait defaults and do nothing:
  the chain's invariant holds with the recorded event added
  (`chain_failed`, `chain_waiting`).
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section Chain

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}

variable {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {api₂ : Api U Q' A'} {b₂ : Nat} {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
  {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
  {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {okT : U64 → Prop}
  {dU : U → U64 → Prop} {okU : Ab → Prop}

variable {Lesson : Type} {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}

/-- `Chain::take_failed_v6` is its upper part's: when the upper part records
each failure it hands up, so does the chain. -/
theorem chain_take_failed
    (upTake : ∀ {u k}, I₂ u k → ∃ o u',
      up.LayerInst.take_failed_v6 u = ok (o, u') ∧
        I₂ u' (k ++ o.toList.map fun t => Ev.failedUp t.val))
    {s : layer.Chain L U Rq' Rq N} {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ o s', (chainT up lo tells learns).LayerInst.take_failed_v6 s = ok (o, s') ∧
      ChainInv lo up I₁ I₂ s' (H ++ o.toList.map fun t => Ev.failedUp t.val) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨o, u', et, iu⟩ := upTake i₂
  refine ⟨o, { s with upper := u' }, ?_, h₁, _, i₁, iu, ?_⟩
  · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.take_failed_v6, et]
  cases o with
  | none => simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  | some t =>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals simp [lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh, dk.lower,
      dk.upper, dk.resolving, dk.failed]

/-- `Chain::resolving_v6` asks the upper part's `header`: when it sends now,
the lower part answers for the unit handed down (`lower`, the inner join's
`JoinResolution.resolving`); when it waits, the upper part answers
(`upRes`); when it refuses, the chain answers none. What the chain answered
is what one of its parts answered. -/
theorem chain_resolving
    {fillsUp : Option (Rq' → Nat)} (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU (fills := fillsUp))
    (lower : ∀ {l h} (q : Rq), I₁ l h → ∃ o l',
      lo.LayerInst.resolving_v6 l q = ok (o, l') ∧
        I₁ l' (h ++ o.toList.map fun t => Ev.resolving t.val))
    (upRes : ∀ {u k} (q : Rq'), I₂ u k → ∃ o u',
      up.LayerInst.resolving_v6 u q = ok (o, u') ∧
        I₂ u' (k ++ o.toList.map fun t => Ev.resolving t.val))
    {s : layer.Chain L U Rq' Rq N} {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (q : Rq')
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ o s', (chainT up lo tells learns).LayerInst.resolving_v6 s q = ok (o, s') ∧
      ChainInv lo up I₁ I₂ s' (H ++ o.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨so, prepared, ehd, ip, -, -, -⟩ := hu.header q i₂
  cases so with
  | Now inner =>
    obtain ⟨o, l', er, il⟩ := lower inner.requested i₁
    refine ⟨o, { s with lower := l', upper := prepared }, ?_, _, h₂, il, ip, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6, ehd, er]
    cases o with
    | none => simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    | some t =>
      refine ⟨⟨?_, ?_, ?_, ?w⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?r, ?_⟩⟩
      case w =>
        intro x hx
        simp [lk.waiting hx]
      case r =>
        intro x hx
        simp at hx
        rcases hx with hx | rfl
        · have hx' := dk.resolving hx
          simp at hx'
          rcases hx' with hx' | hx' <;> simp [hx']
        · simp
      all_goals simp [lk.up, lk.down, lk.failed, eb, ev, ed, eu, ea, eh, dk.lower, dk.upper,
        dk.failed]
  | Later =>
    obtain ⟨o, u', er, iu⟩ := upRes q ip
    refine ⟨o, { s with upper := u' }, ?_, h₁, _, i₁, iu, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6, ehd, er]
    cases o with
    | none => simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    | some t =>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?r, ?_⟩⟩
      case r =>
        intro x hx
        simp at hx
        rcases hx with hx | rfl
        · have hx' := dk.resolving hx
          simp at hx'
          rcases hx' with hx' | hx' <;> simp [hx']
        · simp
      all_goals simp [lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh, dk.lower,
        dk.upper, dk.failed]
  | Never f =>
    refine ⟨none, { s with upper := prepared }, ?_, h₁, h₂, i₁, ip, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6, ehd]
    simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)

/-- `Chain::failed_v6` keeps the trait default and does nothing; the chain's
invariant holds with the failure it took recorded. -/
theorem chain_failed {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (t : U128)
    (inv : ChainInv lo up I₁ I₂ s H) :
    (chainT up lo tells learns).LayerInst.failed_v6 s now t = ok s ∧
      ChainInv lo up I₁ I₂ s (H ++ [Ev.failed t.val]) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  refine ⟨failed_v6_default Rq' Rd N s now t, h₁, h₂, i₁, i₂, lk, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals simp [eb, ev, ed, eu, ea, eh, dk.lower, dk.upper, dk.resolving, dk.failed]

/-- `Chain::waiting_for_v6` keeps the trait default and does nothing: the
chain defers as it would have without, and its invariant holds with the
waiting recorded before the deferral. -/
theorem chain_waiting {s s' : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} {now : U64} (t : U128)
    (ed : (chainT up lo tells learns).LayerInst.deferred s now = ok s')
    (inv : ChainInv lo up I₁ I₂ s' (H ++ [Ev.deferred (callTime now)])) :
    ∃ w d, (chainT up lo tells learns).LayerInst.waiting_for_v6 s t = ok w ∧
      (chainT up lo tells learns).LayerInst.deferred w now = ok d ∧
      ChainInv lo up I₁ I₂ d (H ++ [Ev.waiting t.val, Ev.deferred (callTime now)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed', eu, ea, eh, dl, du, dr, df⟩ := inv
  refine ⟨s, s', by simp [layer.Layer.waiting_for_v6.default], ed, h₁, h₂, i₁, i₂, lk,
    ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals simp_all

end Chain

end Calls
end Machines
