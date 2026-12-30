import LayerLinkAcceptance.InUse.Kind
import LayerLinkAcceptance.InUse.Resolving
import LinkLayer.Top.Form.Agree
import LinkLayer.Top.Form.BareIp.Clock
import LinkLayer.Top.Form.BareIp.Learn
import LinkLayer.Top.Form.BareIp.Meets

/-! # Bare IP is a `Kind` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerForm LinkCalls LinkLayerBareIp

set_option autoImplicit false

namespace LinkInUse

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem bare_advance {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv}
    {h : LinkCrossed} (rel : BareIpConfigRel c₀ s l h) {now : U64}
    (behind : s.now.val ≤ (Machines.callNow now).val) :
    ∃ ticks, OnlyTime (Machines.callNow now).val ticks ∧
      BareIpConfigRel c₀ (LinkEffect.told s now) (l ++ ticks.map .normal) h := by
  have at_ : LinkEffect.advancedNow s.now now = Machines.callNow now :=
    UScalar.eq_of_val_eq (by rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega)
  obtain ⟨ticks, ⟨just, -⟩, after⟩ := rel.tick_to now
  rw [LinkEffect.advancedLink, at_] at after
  exact ⟨ticks, at_ ▸ just, after⟩

theorem bare_kind {c₀ : _root_.Link.Calls.Config} {mtu : U32} (same : c₀.station.deviceMtu = mtu.val) :
    Kind (lm := lm) .Ip mtu c₀ (BareIpConfigRel c₀) (fun s t l h => s.now.val ≤ t.val ∧ BareIpConfigRel c₀ s l h) where
  meets := by
    have meets := LinkReceiveLimit.meets_unlimited (bareIpConfig_meets_rfc (lm := lm) c₀)
    rw [same] at meets
    exact meets
  medium_eq rel := rel.medium_eq
  agrees := by
    rintro s l h ⟨cs, body⟩
    exact ⟨cs, body.runs, ⟨body.inv.addrs4_nodup, body.inv.addrs4_perm⟩, nofun,
      fun ran => resolving_none body.inv.cache_empty body.inv.nd_cache_none ran⟩
  resolving request rel := rel.resolving_v6 request
  offered := fun frame ⟨cs, body⟩ => ⟨cs, { body with kept := kept_offered body.kept frame }⟩
  here rel := ⟨Nat.le_refl _, rel⟩
  clock rel := rel.1
  behind_medium rel := rel.2.medium_eq
  later now rel le _ := ⟨[], (fun _ member => nomatch member), rel.1.trans le, by simpa using rel.2⟩
  advance now rel le := bare_advance rel.2 (rel.1.trans le)
  bare _ rel := rel.2
  address4 request rel := by
    obtain ⟨s', ran, after, clock⟩ := rel.2.address4_step request
    exact ⟨s', ran, clock, clock ▸ rel.1, after⟩
  broadcasts addresses rel _ := by
    obtain ⟨s', ran, after, clock⟩ := rel.2.set_ipv4_broadcasts_step addresses
    exact ⟨s', ran, clock, clock ▸ rel.1, after⟩
  request := by
    intro s t l h request rel
    obtain ⟨s', own, reports, ran, after, clock⟩ := rel.2.request6_step t request
    have starts : CallStarts c₀ l t [] := ⟨(fun _ member => nomatch member), fun cs hrun _ _ p hp => by
      obtain ⟨cs', body⟩ := rel.2
      obtain ⟨_, agree⟩ := linkConfigRuns_agree body.runs hrun
      rw [← agree.owedNs_perm.mem_iff, body.inv.nd_owedNs_nil] at hp
      cases hp⟩
    exact ⟨s', s.now.val, own, reports, [], ran, clock, starts, rel.1, nofun,
      clock ▸ rel.1, by simpa using after⟩
  station := nofun
  learn := by
    intro s s' t l h address mac merged rel _ ran
    obtain ⟨same, _, _, after⟩ := rel.2.learn_step ran
    exact ⟨by rw [same]; exact rel.1, after⟩

end LinkInUse
