import LinkLayer.Lemmas.NoHangs.Defs
import LinkLayer.Step.DisabledV6Eth
import LinkLayer.Top.Nd.Bridge
import CoreProofs.Lemmas.NoHangs

/-! # The link with IPv6 disabled, read through its shadow

An Ethernet link with `device_mtu < 1280` (`DisabledV6EthRel`) is read
through its shadow, the same link with a 1500-octet MTU (`shadowLink`):
the shadow is `NhGround` (`disabled_ground`), and every `Step`, `Rest`,
`Silent` run and wake of the link is one of its shadow (`step_shadow`,
`rest_shadow`, `silent_shadow`; the wake is the shadow's,
`wake_eq_shadow`). `pull`, `prepare`, `emit` and `unsent` commute with the
shadow by `DisabledV6Eth.lean`; `deferred` by its effect equation
(`deferred_shadow`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The links `DisabledV6EthRel c` relates, at some logs. -/
def DisabledLinks (c : _root_.Link.Calls.Config) (s : lm.State) : Prop :=
  ∃ l h, DisabledV6EthRel c s l h

theorem disabled_meets (c : _root_.Link.Calls.Config) :
    MeetsRfc lm.takes linkApi (_root_.Link.Calls.rfc c)
      _root_.Link.Calls.linkReading (max 60 (14 + c.station.deviceMtu))
      (fun _ _ => True) (fun _ _ => True) (DisabledV6EthRel c)
      _root_.Link.Calls.linkSized (fun _ n => n ≤ max 60 (14 + c.station.deviceMtu))
      (arrivalEvidence := some fun _ => False) :=
  disabled_v6_eth_meets_rfc_but_arrive c (LinkLayerNdBridge.topDeps (shadowCfg c))

theorem disabled_inv {c : _root_.Link.Calls.Config} {s : lm.State} (p : DisabledLinks c s) :
    ∃ q, DisabledV6EthInv c s q := by
  obtain ⟨l, h, q, -, -, inv⟩ := p
  exact ⟨q, inv⟩

/-- **The shadow of a link with IPv6 disabled is `NhGround`.** -/
theorem disabled_ground {c : _root_.Link.Calls.Config} {s : lm.State} (p : DisabledLinks c s) :
    NhGround (shadowLink s) := by
  obtain ⟨q, inv⟩ := disabled_inv p
  exact ⟨_, _, inv.shadow, inv.solicit_inv, inv.cap⟩

theorem disabled_prepare_keeps {c : _root_.Link.Calls.Config} {s s₁ : lm.State} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (p : DisabledLinks c s) (e : lm.layer.prepare s now = ok (o, s₁)) : DisabledLinks c s₁ := by
  obtain ⟨l, h, rel⟩ := p
  obtain ⟨o', t, es, e', rel', -⟩ := (disabled_meets c).prepare now rel
  have e'' : lm.layer.prepare s now = ok (o', t) := e'
  rw [e] at e''
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj e''
  exact ⟨_, _, rel'⟩

/-- `deferred` commutes with the shadow. -/
theorem deferred_shadow {s s' : lm.State} {now : U64} (h : lm.layer.deferred s now = ok s') :
    lm.layer.deferred (shadowLink s) now = ok (shadowLink s') := by
  have e := LinkEffect.deferred_eq lm.mem s now
  have h' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred lm.mem s now =
      ok s' := h
  rw [h', ok.injEq] at e
  subst e
  exact LinkEffect.deferred_eq lm.mem (shadowLink s) now

/-- **Every `Step` of the link is one of its shadow.** -/
theorem step_shadow {c : _root_.Link.Calls.Config} {s s' : lm.State} {now : U64} {sent : Bool}
    (p : DisabledLinks c s) (st : Step lm.takes now s sent s') :
    Step lm.takes now (shadowLink s) sent (shadowLink s') := by
  obtain ⟨q, inv⟩ := disabled_inv p
  cases st with
  | taken e => exact .taken (pull_shadow_comm inv now _ _ e).1
  | up e => exact .up (pull_shadow_comm inv now _ _ e).1
  | emit e len w =>
    obtain ⟨q₁, inv₁⟩ := disabled_inv (disabled_prepare_keeps p e)
    exact .emit (prepare_shadow_comm inv now _ _ e).1 len (emit_shadow_comm inv₁ now _ _ _ w).1
  | unsent e u =>
    obtain ⟨q₁, inv₁⟩ := disabled_inv (disabled_prepare_keeps p e)
    exact .unsent (prepare_shadow_comm inv now _ _ e).1 (unsent_shadow_comm inv₁ now _ _ u).1
  | deferred e d =>
    exact .deferred (prepare_shadow_comm inv now _ _ e).1 (deferred_shadow d)

/-- **Every `Rest` of the link is one of its shadow.** -/
theorem rest_shadow {c : _root_.Link.Calls.Config} {s s' : lm.State} {now : U64}
    (p : DisabledLinks c s) (re : Rest lm.takes now s s') :
    Rest lm.takes now (shadowLink s) (shadowLink s') := by
  obtain ⟨s₁, e, pl⟩ := re
  obtain ⟨q, inv⟩ := disabled_inv p
  obtain ⟨q₁, inv₁⟩ := disabled_inv (disabled_prepare_keeps p e)
  exact ⟨shadowLink s₁, (prepare_shadow_comm inv now _ _ e).1, (pull_shadow_comm inv₁ now _ _ pl).1⟩

/-- **Every `Silent` run of the link is one of its shadow.** -/
theorem silent_shadow {c : _root_.Link.Calls.Config} {s s' : lm.State} {now : U64} {n : Nat}
    (p : DisabledLinks c s) (run : Silent lm.takes now s n s') :
    Silent lm.takes now (shadowLink s) n (shadowLink s') := by
  revert p
  induction run with
  | nil => exact fun _ => .nil _
  | step st _ ih =>
    exact fun p => .step (step_shadow p st) (ih (keepsStep_of_meetsRfc (disabled_meets c) p st))
  | rest re ew le ne _ ih =>
    exact fun p => .rest (rest_shadow p re) ew le ne
      (ih (keepsRest_of_meetsRfc (disabled_meets c) p re))

#print axioms disabled_ground
#print axioms step_shadow
#print axioms rest_shadow
#print axioms silent_shadow

end LinkNoHangs
