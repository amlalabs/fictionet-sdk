import LayerLinkAcceptance.InUse.Kind
import LayerLinkAcceptance.InUse.Resolving
import LinkLayer.Top.Called.Spaced
import LinkLayer.Top.Form.Ethernet.Meets
import LinkLayer.Top.Form.Setters.LearnStep
import LinkLayer.Top.Form.Setters.StationAddress

/-! # Ethernet with IPv6 is a `Kind` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerForm LinkCalls

set_option autoImplicit false

namespace LinkInUse

theorem ethernet_kind {c₀ : _root_.Link.Calls.Config} {mtu : U32} (same : c₀.station.deviceMtu = mtu.val) :
    Kind .Ethernet mtu c₀ (LinkConfigRel c₀) (LinkClockRel c₀) where
  meets := linkConfigRel_meets_rfc_for_bundle mtu same
  medium_eq rel := (linkConfigRel_linkCoherent rel).1
  agrees := by
    rintro s l h ⟨cs, body⟩
    refine ⟨cs, body.runs, ⟨body.inv.addrs4_nodup, body.inv.addrs4_perm⟩, fun _ => ?_,
      fun ran => resolving_iff body.inv ran⟩
    rw [← linkConfigRuns_address body.runs]
    exact body.inv.station_mac.symm
  resolving request rel := linkConfigRel_resolving_v6 rel request
  offered := fun frame ⟨cs, body⟩ => ⟨cs, { body with kept := kept_offered body.kept frame }⟩
  here := .of_linkConfigRel
  clock := fun ⟨_, body⟩ => body.clock_le
  behind_medium := fun ⟨_, body⟩ => body.at_target.inv.medium
  later now rel le _ := let ⟨ticks, one_time, after⟩ := rel.later le; ⟨ticks, one_time.1, after⟩
  advance now rel le := by
    obtain ⟨s', ticks, ran, _, one_time, after⟩ := rel.recover_by_advance le
    have behind : _ ≤ (Machines.callNow now).val := Nat.le_trans (rel.choose_spec.clock_le) le
    rw [LinkEffect.advance_told Mem behind, ok.injEq] at ran
    exact ⟨ticks, one_time, ran ▸ after⟩
  bare := nofun
  address4 request rel := rel.address4_step request
  broadcasts addresses rel called := rel.set_ipv4_broadcasts_step (fun _ => called.emptySpaced) addresses
  request := by
    intro s t l h request rel
    obtain ⟨s', own, reports, ticks, ran, clock, one_time, after⟩ := rel.request6_step (Nat.le_refl _) request
    exact ⟨s', t.val, own, reports, ticks, ran, clock, one_time, Nat.le_refl _, fun _ _ => rfl, after⟩
  station mac individual _ rel := rel.set_address_step mac individual
  learn := by
    intro s s' t l h address mac merged rel ran
    obtain ⟨_, other, again, _, _, after⟩ := rel.learn_step address mac
    obtain rfl := (Library.ok_pair_inj (again.symm.trans ran)).2
    exact after.symm

end LinkInUse
