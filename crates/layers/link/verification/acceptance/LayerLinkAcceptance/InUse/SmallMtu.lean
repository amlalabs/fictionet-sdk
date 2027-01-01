import LayerLinkAcceptance.InUse.Kind
import LayerLinkAcceptance.InUse.Resolving
import LinkLayer.Top.Form.Address
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.DisabledV6.Meets
import LinkLayer.Top.Form.Setters.LearnStep
import LinkLayer.Top.Form.Setters.StationAddress

/-! # Ethernet under 1280 octets, where IPv6 does not run, is a `Kind` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerForm LinkCalls

set_option autoImplicit false

namespace LinkInUse

variable {lm : _root_.Link.Calls.LinkMemory}

theorem small_mtu_kind {c₀ : _root_.Link.Calls.Config} {mtu : U32} (same : c₀.station.deviceMtu = mtu.val)
    (small : mtu.val < 1280) :
    Kind (lm := lm) .Ethernet mtu c₀ (DisabledV6EthConfigRel c₀) (DisabledV6EthClockRel c₀) where
  meets := disabledV6EthConfigRel_meets_rfc_for_bundle mtu same
  medium_eq rel := (disabledV6EthConfigRel_readback rel).1
  agrees := by
    rintro s l h ⟨cs, body⟩
    refine ⟨cs, body.runs, ⟨body.inv.shadow.addrs4_nodup, body.inv.shadow.addrs4_perm⟩, fun _ => ?_,
      fun ran => resolving_none body.inv.nd_empty.cache_empty body.inv.nd_empty.q_cache_none ran⟩
    rw [← linkConfigRuns_address body.runs]
    exact body.inv.shadow.station_mac.symm
  resolving request rel := disabledV6EthConfigRel_resolving_v6 rel request
  offered := fun frame ⟨cs, body⟩ => ⟨cs, { body with kept := kept_offered body.kept frame }⟩
  here := .of_configRel
  clock rel := rel.clock_le
  behind_medium rel := (disabledV6EthConfigRel_readback rel.at_target).1
  later now rel le cap := let ⟨ticks, one_time, after⟩ := rel.later le cap; ⟨ticks, one_time.1, after⟩
  advance now rel le := by
    have capped : (Machines.callNow now).val < U64.max := by
      rw [Machines.callNow_val]; have := u64_max_nat; omega
    let ⟨ticks, one_time, after⟩ := rel.at_target.tick_to le capped
    exact ⟨ticks, one_time.1, after⟩
  bare := nofun
  address4 request rel := by
    obtain ⟨s', ran, after, clock⟩ := rel.address4_step request
    exact ⟨s', ran, clock, after⟩
  broadcasts addresses rel _ := by
    obtain ⟨s', ran, after, clock⟩ := rel.set_ipv4_broadcasts_step addresses
    exact ⟨s', ran, clock, after⟩
  request := by
    intro s t l h request rel
    have starts : CallStarts c₀ l t [] := ⟨(fun _ member => nomatch member), fun cs after enabled => by
      obtain ⟨cs', body⟩ := rel.at_target
      obtain ⟨_, agree⟩ := linkConfigRuns_agree body.runs after
      rw [← agree.ipv6Disabled_eq, body.inv.q_ipv6_disabled] at enabled
      cases enabled⟩
    exact ⟨s, t.val, [], [], [], rel.request6_run t request, rfl, starts, Nat.le_refl _,
      fun _ large => absurd large (Nat.not_le.mpr small), by simpa using rel.request6_step t request⟩
  station mac individual _ rel :=
    ⟨rel.clock_le, rel.at_target.set_address_step mac individual⟩
  learn := by
    intro s s' t l h address mac merged rel _ ran
    obtain ⟨forgot, rel, lost, pairs, _⟩ := rel.forget_displaced
    obtain ⟨_, other, again, _, _, after⟩ := rel.learn_step pairs address mac
    obtain rfl := (Library.ok_pair_inj (again.symm.trans ran)).2
    exact after.symm.imp_right fun after => ⟨forgot, lost, after⟩

end LinkInUse
