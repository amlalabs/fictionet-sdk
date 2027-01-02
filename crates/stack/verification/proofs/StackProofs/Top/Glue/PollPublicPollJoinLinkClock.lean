import LinkLayer.Top.Form.BareIp.ClockRel
import LinkLayer.Top.Form.PlacesHeard
import StackProofs.Top.Glue.PollLinkSettingsStamped
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore

/-! # Link's clock step, at the relation of each medium -/

open Aeneas Aeneas.Std
open LinkLayerState LinkLayerForm
open Machines.Calls (Stamped)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A later time is a step of Link's history, at the relation of each size of Ethernet. -/
theorem configured_clock_step {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {link : p.link.State}
    {log : List LinkConfigEv} {h : List PollLinkEv} (rel : configuredLinkRelForMedium cfg deviceMtu .Ethernet link log h)
    (now : U64) :
    ∃ ticks, OnlyTime ((linkConfigRfc cfg).clock log now) ticks ∧
      configuredLinkRelForMedium cfg deviceMtu .Ethernet (LinkEffect.advancedLink link now) (log ++ ticks.map .normal) h := by
  have time : (LinkEffect.advancedNow link.now now).val = (linkConfigRfc cfg).clock log now := by
    rw [LinkEffect.advancedNow_val, ← configuredLinkRel_latest rel]; rfl
  unfold configuredLinkRelForMedium at rel ⊢
  dsimp only at rel ⊢
  split at rel <;> rename_i size
  · rw [ite_eq_left size]
    obtain ⟨rel, limit⟩ := rel
    obtain ⟨ticks, timed, next⟩ := rel.tick_to (targetClock := LinkEffect.advancedNow link.now now)
      (by rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _)
    exact ⟨ticks, time ▸ timed.1, next, limit⟩
  · rw [ite_eq_right size]
    obtain ⟨rel, limit⟩ := rel
    have below := rel.now_lt_max
    have value := LinkEffect.advancedNow_val link.now now
    obtain ⟨ticks, just, next⟩ := rel.tick_to (later := LinkEffect.advancedNow link.now now)
      (by omega) (by omega)
    exact ⟨ticks, time ▸ just.1, next, limit⟩

/-- A later time is a step of Link's history, at the relation of each size of Ethernet. -/
theorem configured_clock_step_with_arp_record {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {link : p.link.State}
    {log : List LinkConfigEv} {h : List PollLinkEv} (rel : configuredLinkRelForMedium cfg deviceMtu .Ethernet link log h)
    (now : U64) (within : link.now.val < U64.max) :
    ∃ ticks, OnlyTime ((linkConfigRfc cfg).clock log now) ticks ∧
      configuredLinkRelForMedium cfg deviceMtu .Ethernet (LinkEffect.advancedLink link now) (log ++ ticks.map .normal) h ∧
      (LinkArpRecord cfg link log →
        LinkArpRecord cfg (LinkEffect.advancedLink link now) (log ++ ticks.map .normal)) := by
  have time : (LinkEffect.advancedNow link.now now).val = (linkConfigRfc cfg).clock log now := by
    rw [LinkEffect.advancedNow_val, ← configuredLinkRel_latest rel]; rfl
  have lower : link.now.val ≤ (LinkEffect.advancedNow link.now now).val := by
    rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _
  have upper : (LinkEffect.advancedNow link.now now).val < U64.max := by
    rw [LinkEffect.advancedNow_val]
    have clamped : min now.val (U64.max - 1) < U64.max := by omega
    exact Nat.max_lt.mpr ⟨clamped, within⟩
  unfold configuredLinkRelForMedium at rel ⊢
  dsimp only at rel ⊢
  split at rel <;> rename_i size
  · rw [ite_eq_left size]
    obtain ⟨rel, limit⟩ := rel
    obtain ⟨ticks, timed, stage, record⟩ :=
      (LinkClockRel.of_linkConfigRel rel).later_with_arp_record lower upper
    obtain ⟨cs, stage⟩ := stage
    exact ⟨ticks, time ▸ timed.1, ⟨⟨cs, stage.at_target⟩, limit⟩, record⟩
  · rw [ite_eq_right size]
    obtain ⟨rel, limit⟩ := rel
    obtain ⟨ticks, timed, stage, record⟩ :=
      (DisabledV6EthClockRel.of_configRel rel).later_with_arp_record lower upper
    exact ⟨ticks, time ▸ timed.1, ⟨stage.at_target, limit⟩, record⟩

/-- **Link is told the time of a call and nothing else.** What it logs is normal and on that clock. -/
theorem PublicBase.link_clock_step (base : PublicBase p) {link : p.link.State} {l : List LinkConfigEv} {h : List PollLinkEv}
    (rel : base.link.Rel₁ link l h) (now : U64) :
    ∃ es, base.link.Rel₁ (LinkEffect.advancedLink link now) (l ++ es) h ∧
      (∀ e ∈ es, LinkEvNormal e) ∧ Stamped base.link.r₁ l now (l ++ es) ∧
      (base.medium = .Ethernet → link.now.val < U64.max → LinkArpRecord base.linkCfg link l →
        LinkArpRecord base.linkCfg (LinkEffect.advancedLink link now) (l ++ es)) ∧
      LinkPlacesHeard base.linkCfg l es := by
  obtain ⟨ticks, just, next, record⟩ :
      ∃ ticks, OnlyTime ((linkConfigRfc base.linkCfg).clock l now) ticks ∧
        base.link.Rel₁ (LinkEffect.advancedLink link now) (l ++ ticks.map .normal) h ∧
        (base.medium = .Ethernet → link.now.val < U64.max → LinkArpRecord base.linkCfg link l →
          LinkArpRecord base.linkCfg (LinkEffect.advancedLink link now) (l ++ ticks.map .normal)) := by
    rw [base.linkRel] at rel ⊢
    generalize base.medium = medium at rel ⊢
    cases medium with
    | Ip =>
      have after := rel.1.ticked (now := LinkEffect.advancedNow link.now now) (Nat.le_max_right (Machines.callTime now) _) (by
        rw [LinkEffect.advancedNow_val]
        exact max_le_max_left _ rel.1.now_le_latest)
      exact ⟨[.tick _], fun e member => .inl (List.mem_singleton.mp member), ⟨after, rel.2⟩, nofun⟩
    | Ethernet =>
      by_cases within : link.now.val < U64.max
      · obtain ⟨ticks, just, next, record⟩ := configured_clock_step_with_arp_record rel now within
        exact ⟨ticks, just, next, fun _ _ => record⟩
      · obtain ⟨ticks, just, next⟩ := configured_clock_step rel now
        exact ⟨ticks, just, next, fun _ clock => (within clock).elim⟩
  rw [← base.linkRfc] at just
  exact ⟨_, next, linkEvNormal_map_normal ticks, base.settings_stamped rel next (onlyTime_settings just)
    (requestsPutOff_of_no_request6 fun _ _ _ _ here => by
      obtain ⟨_, _, same⟩ := List.mem_map.mp here
      cases same), record, .settings (onlyTime_settings just)⟩

#print axioms PublicBase.link_clock_step

end StackGlue.Poll
