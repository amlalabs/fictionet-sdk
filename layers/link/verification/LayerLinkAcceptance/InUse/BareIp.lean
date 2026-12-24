import LayerLinkAcceptance.InUse.Kind
import LayerLinkAcceptance.InUse.Resolving
import LinkLayer.Top.Form.BareIp.Learn
import LinkLayer.Top.Form.BareIp.Meets

/-! # Bare IP is a `Kind` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerForm LinkCalls LinkLayerBareIp

set_option autoImplicit false

namespace LinkInUse

private theorem bare_advance {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {l : List LinkConfigEv}
    {h : LinkCrossed} (rel : BareIpLogRel False c₀ s l h) {now : U64}
    (behind : s.now.val ≤ (Machines.callNow now).val) :
    ∃ ticks, OnlyTime (Machines.callNow now).val ticks ∧
      BareIpLogRel False c₀ (LinkEffect.told s now) (l ++ ticks.map .normal) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨ran, clock, step, inv⟩ := bare_tick_own body.inv now
  have at_ : (if Machines.callNow now > s.now then Machines.callNow now else s.now) = Machines.callNow now :=
    UScalar.eq_of_val_eq (by rw [clock, Machines.callNow_val]; rw [Machines.callNow_val] at behind; omega)
  rw [at_] at step inv
  have after := body.extend_normal (s' := LinkEffect.told s now) (LinkLayerProgress.runs_single_step step) inv
    body.used_le (xs := [])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  rw [List.append_nil] at after
  exact ⟨[.tick (Machines.callNow now).val], fun e member => .inl (List.mem_singleton.mp member), _, after⟩

theorem bare_kind {c₀ : _root_.Link.Calls.Config} {mtu : U32} (same : c₀.station.deviceMtu = mtu.val) :
    Kind .Ip mtu c₀ (BareIpLogRel False c₀) (fun s t l h => s.now.val ≤ t.val ∧ BareIpLogRel False c₀ s l h) where
  meets := by
    have meets := LinkReceiveLimit.meets_unlimited (bareIpConfig_meets_rfc (ahead := False) c₀)
    rw [same] at meets
    exact meets
  medium_eq rel := rel.medium_eq
  agrees := by
    rintro s l h ⟨cs, body⟩
    exact ⟨cs, body.runs, body.inv.addrs4_eq, nofun,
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
    rw [← rel.2.now_eq_latest] at after
    exact ⟨s', s.now.val, own, reports, [], ran, clock, (fun _ member => nomatch member), rel.1, nofun,
      clock ▸ rel.1, by simpa using after⟩
  station := nofun
  learn := by
    intro s s' t l h address mac merged rel ran
    obtain ⟨same, _, _, after⟩ := rel.2.learn_step ran
    exact ⟨by rw [same]; exact rel.1, after⟩

end LinkInUse
