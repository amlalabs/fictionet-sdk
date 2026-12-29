import LinkLayer.Lemmas.NoHangs.Shadow

/-! # Every move of a shadow lands on a shadow

The shadows of the links `DisabledV6EthRel c` relates are kept by every
`Step`: from a related `s`, every call `MeetsRfc` answers succeeds
(`disabled_meets`), the answers commute with the shadow (`pull_shadow_comm`,
`prepare_shadow_comm`, `emit_shadow_comm`, `unsent_shadow_comm`,
`deferred_shadow`), and the calls are functions, so a `Step` of
`shadowLink s` reaches `shadowLink s'` for the `s'` the same `Step` of `s`
reaches, which is related (`keepsStep_of_meetsRfc`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The shadows of the links `DisabledV6EthRel c` relates. -/
def DisabledShadows (c : _root_.Link.Calls.Config) (x : lm.State) : Prop :=
  ∃ s, DisabledLinks c s ∧ x = shadowLink s

theorem shadows_ground {c : _root_.Link.Calls.Config} {x : lm.State}
    (px : DisabledShadows c x) : NhGround x := by
  obtain ⟨s, p, rfl⟩ := px
  exact disabled_ground p

/-- **Every `Step` of a shadow of a related link reaches the shadow of a
related link.** -/
theorem shadow_step_keeps {c : _root_.Link.Calls.Config} {x b : lm.State} {now : U64}
    {sent : Bool} (px : DisabledShadows c x) (st : Step lm.takes now x sent b) :
    DisabledShadows c b := by
  obtain ⟨s, p, rfl⟩ := px
  have hm := disabled_meets (lm := lm) c
  obtain ⟨q, inv⟩ := disabled_inv p
  obtain ⟨l, h, rel⟩ := id p
  cases st with
  | taken e =>
    obtain ⟨p', s', -, e', -⟩ := hm.pull now rel
    have e2 := (pull_shadow_comm inv now _ _ e').1
    rw [e] at e2
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj e2
    exact ⟨s', keepsStep_of_meetsRfc hm p (.taken e'), rfl⟩
  | up e =>
    obtain ⟨p', s', -, e', -⟩ := hm.pull now rel
    have e2 := (pull_shadow_comm inv now _ _ e').1
    rw [e] at e2
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj e2
    exact ⟨s', keepsStep_of_meetsRfc hm p (.up e'), rfl⟩
  | @emit s₁ _ hd out out' e len w =>
    obtain ⟨o, t, _, e', rel', -, some', -⟩ := hm.prepare now rel
    have e2 := (prepare_shadow_comm inv now _ _ e').1
    have e3 : lm.layer.prepare (shadowLink s) now = ok (some hd, s₁) := e
    rw [e3] at e2
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj e2
    obtain ⟨-, -, -, emits, -⟩ := some' hd rfl
    obtain ⟨s'', out'', -, w', -⟩ := emits out len
    obtain ⟨q₁, inv₁⟩ := disabled_inv ⟨_, _, rel'⟩
    have w2 := (emit_shadow_comm inv₁ now _ _ _ w').1
    have w3 : lm.layer.emit (shadowLink t) now out = ok (b, out') := w
    rw [w3] at w2
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj w2
    exact ⟨s'', keepsStep_of_meetsRfc hm p (.emit e' len w'), rfl⟩
  | @unsent s₁ _ hd f e u =>
    obtain ⟨o, t, _, e', rel', -, some', -⟩ := hm.prepare now rel
    have e2 := (prepare_shadow_comm inv now _ _ e').1
    have e3 : lm.layer.prepare (shadowLink s) now = ok (some hd, s₁) := e
    rw [e3] at e2
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj e2
    obtain ⟨-, -, -, -, unsents, -⟩ := some' hd rfl
    obtain ⟨s'', -, u', -⟩ := unsents f
    obtain ⟨q₁, inv₁⟩ := disabled_inv ⟨_, _, rel'⟩
    have u2 := (unsent_shadow_comm inv₁ now f _ u').1
    have u3 : lm.layer.unsent (shadowLink t) now f = ok b := u
    rw [u3, ok.injEq] at u2
    subst u2
    exact ⟨s'', keepsStep_of_meetsRfc hm p (.unsent e' u'), rfl⟩
  | @deferred s₁ _ hd e d =>
    obtain ⟨o, t, _, e', -, -, some', -⟩ := hm.prepare now rel
    have e2 := (prepare_shadow_comm inv now _ _ e').1
    have e3 : lm.layer.prepare (shadowLink s) now = ok (some hd, s₁) := e
    rw [e3] at e2
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj e2
    obtain ⟨-, -, -, -, -, s'', -, d', -⟩ := some' hd rfl
    have d2 := deferred_shadow d'
    have d3 : lm.layer.deferred (shadowLink t) now = ok b := d
    rw [d3, ok.injEq] at d2
    subst d2
    exact ⟨s'', keepsStep_of_meetsRfc hm p (.deferred e' d'), rfl⟩

#print axioms shadow_step_keeps

end LinkNoHangs
