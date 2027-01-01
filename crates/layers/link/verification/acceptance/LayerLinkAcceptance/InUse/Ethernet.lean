import LayerLinkAcceptance.InUse.Kind
import LayerLinkAcceptance.InUse.Resolving
import LinkLayer.Top.Form.Address
import LinkLayer.Top.Form.Ethernet.Meets
import LinkLayer.Top.Form.Setters.LearnStep
import LinkLayer.Top.Form.Setters.StationAddress

/-! # Ethernet with IPv6 is a `Kind` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerForm LinkCalls

set_option autoImplicit false

namespace LinkInUse

variable {lm : _root_.Link.Calls.LinkMemory}

theorem ethernet_kind {c₀ : _root_.Link.Calls.Config} {mtu : U32} (same : c₀.station.deviceMtu = mtu.val) :
    Kind (lm := lm) .Ethernet mtu c₀ (LinkConfigRel c₀) (LinkClockRel c₀) where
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
    rw [LinkEffect.advance_told lm.mem behind, ok.injEq] at ran
    exact ⟨ticks, one_time, ran ▸ after⟩
  bare := nofun
  address4 request rel := rel.address4_step request
  broadcasts addresses rel _ := rel.set_ipv4_broadcasts_step addresses
  request := by
    intro s t l h request rel
    obtain ⟨s', own, reports, ticks, cs1, ran, clock, one_time, body1, after⟩ := rel.request6_step (Nat.le_refl _) request
    let events := ticks.map LinkConfigEv.normal ++ (LinkLayerProgress.startEvents cs1.state.nd t.val).map LinkConfigEv.normal
    have starts : CallStarts c₀ l t events := by
      refine ⟨fun e he => ?_, fun cs hrun _ waits p hp => ?_⟩
      · rcases List.mem_append.mp he with h1 | h2
        · exact .inl fun _ hm => justTime_of_only one_time (Nat.le_refl _) _ (List.mem_singleton.mp hm ▸ h1)
        · obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp h2
          rcases LinkLayerProgress.mem_startEvents hev with rfl | ⟨target, act, rfl⟩
          · exact .inl fun _ hm => by rw [List.mem_singleton.mp hm]; exact .inl ⟨t.val, Nat.le_refl _, rfl⟩
          · exact .inr ⟨target, act, rfl⟩
      · obtain ⟨cs0, hrun0, hrun_t⟩ := LinkLayerProgress.runs_split_append body1.at_target.runs
        obtain ⟨_, agree⟩ := linkConfigRuns_agree hrun0 hrun
        have hkeep : ∀ {ts : List _root_.Link.Calls.Ev} {c1 : LinkConfigState},
            OnlyTime t.val ts →
            Machines.Rfc.Runs (fun x => x = cs0) (LinkConfigStep c₀) (ts.map .normal) c1 →
            c1.state.nd.own = cs0.state.nd.own ∧ c1.state.nd.owedNs = cs0.state.nd.owedNs := by
          intro ts c1 hts hrt
          induction ts using List.reverseRecOn generalizing c1 with
          | nil =>
            rw [List.map_nil] at hrt
            generalize hl : ([] : List LinkConfigEv) = l0 at hrt
            cases hrt with
            | nil he => subst he; exact ⟨rfl, rfl⟩
            | snoc _ _ => simp at hl
          | append_singleton pre e ih =>
            rw [List.map_append, List.map_singleton] at hrt
            obtain ⟨cs_m, hpre, hlast⟩ := LinkLayerProgress.runs_split_append hrt
            have hst : LinkConfigStep c₀ cs_m (.normal e) c1 := by
              generalize hl : ([LinkConfigEv.normal e] : List LinkConfigEv) = l0 at hlast
              cases hlast with
              | nil _ => simp at hl
              | @snoc log_l q_a _ ev_l run_z took =>
                have hnil : log_l = [] ∧ ev_l = LinkConfigEv.normal e := by
                  cases log_l with
                  | nil => exact ⟨rfl, by simpa using hl.symm⟩
                  | cons x xs => simp at hl
                obtain ⟨rfl, rfl⟩ := hnil
                have hqa : q_a = cs_m := by
                  generalize hz : ([] : List LinkConfigEv) = l1 at run_z
                  cases run_z with
                  | nil h => exact h
                  | snoc _ _ => simp at hz
                exact hqa ▸ took
            obtain ⟨ho, hw⟩ := ih (fun x hx => hts x (List.mem_append_left _ hx)) hpre
            rcases hts e (by simp) with rfl | ⟨_, _, rfl⟩
            · obtain ⟨⟨_, _, _, state⟩, _⟩ := hst
              exact ⟨by rw [state]; exact ho, by rw [state]; exact hw⟩
            · obtain ⟨⟨_, _, _, _, state, _⟩, _⟩ := hst
              exact ⟨by rw [state]; exact ho, by rw [state]; exact hw⟩
        obtain ⟨hown, howed⟩ := hkeep one_time hrun_t
        have waits1 : cs1.state.nd.AwaitsTest := by
          unfold _root_.Link.Calls.NdState.AwaitsTest _root_.Link.Calls.NdState.assignedUnicast
            _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test at waits ⊢
          rwa [hown, agree.own_eq]
        have hp1 : p ∈ cs1.state.nd.owedNs := howed ▸ agree.owedNs_perm.mem_iff.mpr hp
        exact List.mem_append_right _ (List.mem_map_of_mem (LinkLayerProgress.putsOff_startEvents waits1 p hp1))
    exact ⟨s', t.val, own, reports, events, ran, clock, starts, Nat.le_refl _, fun _ _ => rfl,
      by simpa [events, List.append_assoc] using after⟩
  station mac individual _ rel := rel.set_address_step mac individual
  learn := by
    intro s s' t l h address mac merged rel early ran
    obtain ⟨forgot, rel, lost, pairs, _⟩ := rel.forget_displaced
    obtain ⟨_, other, again, _, _, after⟩ := rel.learn_step early pairs address mac
    obtain rfl := (Library.ok_pair_inj (again.symm.trans ran)).2
    exact after.symm.imp_right fun after => ⟨forgot, lost, after⟩

end LinkInUse
