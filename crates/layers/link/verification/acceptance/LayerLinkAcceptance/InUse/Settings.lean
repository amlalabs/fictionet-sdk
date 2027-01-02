import LayerLinkAcceptance.InUse.Related
import LinkLayer.Effect.ReceiveLimit.ConfigureAddress4
import LinkLayer.Effect.ReceiveLimit.ConfigureBroadcasts
import LinkLayer.Effect.ReceiveLimit.ConfigureRequest
import LinkLayer.Top.CalledTables
import LinkLayer.Top.Form.Setters.StationAddress
import LinkLayer.Top.Learn
import LinkLayer.Top.ReachedClock

/-! # The settings of a link with a receive limit -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerForm LinkLayerTop LinkLayerArp LinkCalls LinkReceiveLimit

set_option autoImplicit false

namespace LinkInUse

unseal LinkLayerTop.limited

variable {lm : _root_.Link.Calls.LinkMemory}

variable {medium : Medium} {mtu : U32} {c₀ : _root_.Link.Calls.Config}
  {Base : lm.State → List LinkConfigEv → LinkCrossed → Prop}
  {Behind : lm.State → U64 → List LinkConfigEv → LinkCrossed → Prop}

/-- With its limit taken away the link is one that calls lead to as well. -/
private theorem Settled.unlimited {mtu : U32} {config : memory.Config} {s : lm.State} (settled : Settled mtu config s) :
    LinkCalled config True (LinkLayerTop.limited core.num.Usize.MAX s) :=
  settled.called.set_receive_limit (limit := core.num.Usize.MAX) rfl

theorem Kind.settings (kind : Kind medium mtu c₀ Base Behind) (config : memory.Config)
    (four : config.addresses.val ≤ 4) :
    Settings c₀ (shipped lm) config medium mtu (related Base mtu config)
      (ahead Behind mtu config) where
  here := kind.at_clock
  later := by
    intro limit s t l h now rel le cap
    obtain ⟨ticks, one_time, after⟩ := kind.later now rel.1 le cap
    exact ⟨_, justTime_of_only one_time (Nat.le_refl _), after, rel.2.1, rel.2.2.1, cap⟩
  advance := by
    intro limit s t l h now rel le
    obtain ⟨ran, events, one_time, after⟩ := kind.tell rel le
    have behind := Nat.le_trans (kind.clock rel.1 :) le
    refine ⟨_, events, ran, rfl, one_time, after, fun is => ⟨
      ReachedClock.arrive behind (Nat.le_refl _) ((kind.behind_medium rel.1 :).trans is),
      ReachedClock.prepare behind (Nat.le_refl _), LinkEffect.pull_told lm.mem behind⟩, LinkEffect.wake_told lm.mem behind⟩
  bare is rel := ⟨⟨kind.bare is rel.1, rel.2.1⟩, rel.2.2.1⟩
  set_receive_limit := by
    intro limit s t l h limit' rel
    have ran : Link.set_receive_limit lm.mem s limit' = ok { s with receive_limit := limit' } := rfl
    exact ⟨_, ran, rfl, rel.1, rfl, ⟨.set_receive_limit rel.2.2.1.called ran, rel.2.2.1.device_mtu⟩, rel.2.2.2⟩
  address4 := by
    intro limit s t l h request rel
    obtain ⟨x, ran, clock, after⟩ := kind.address4 request rel.1
    obtain ⟨s', own, rfl, keeps⟩ := lift_link (call := (Link.address4 lm.mem · request)) (address4_kept lm.mem request) ran
    exact ⟨s', own, clock, after, keeps.trans rel.2.1,
      rel.2.2.1.after (.address4 · own) fun K old => K.step old (address4_step_kept own) id, rel.2.2.2⟩
  set_ipv4_broadcasts := by
    intro limit s t l h broadcasts rel
    obtain ⟨x, ran, clock, after⟩ := kind.broadcasts broadcasts rel.1 rel.2.2.1.unlimited
    obtain ⟨s', own, rfl, keeps⟩ := lift_link (call := (Link.set_ipv4_broadcasts lm.mem · broadcasts))
      (set_ipv4_broadcasts_kept lm.mem broadcasts) ran
    have room : min (LinkLayerTop.limited core.num.Usize.MAX s).broadcasts_capacity.val 4 = config.addresses.val := by
      rw [show (LinkLayerTop.limited core.num.Usize.MAX s).broadcasts_capacity = config.addresses from rel.2.2.1.called.places.1]
      exact Nat.min_eq_left four
    rw [room] at after
    exact ⟨s', own, clock, after, keeps.trans rel.2.1,
      ⟨.set_ipv4_broadcasts rel.2.2.1.called own,
        (congrArg (·.1) (set_ipv4_broadcasts_settings own).2).trans rel.2.2.1.device_mtu⟩, rel.2.2.2⟩
  request := by
    intro limit s t l h request rel
    obtain ⟨x, time, addresses, reports, events, ran, clock, starts, early, on, after⟩ := kind.request request rel.1
    obtain ⟨s', own, rfl, keeps⟩ := lift_link (call := (discovery.Link.request lm.mem · t request))
      (request_kept lm.mem t request) ran
    exact ⟨s', time, addresses, reports, events, own, clock, starts, early, on, after,
      keeps.trans rel.2.1,
      rel.2.2.1.after (.request · own) fun K old => K.step old (request_step_kept own), rel.2.2.2⟩
  set_hardware_addr := by
    intro limit s t l h address rel
    have is : s.medium = medium := (kind.behind_medium rel.1 :)
    cases medium with
    | Ip =>
      cases address with
      | none => exact LinkHardware.set_hardware_addr_ip_none lm.mem s is
      | some mac => exact LinkHardware.set_hardware_addr_ip_some lm.mem s mac is
    | Ethernet =>
      cases address with
      | none => exact LinkHardware.set_hardware_addr_ethernet_none lm.mem s is
      | some mac =>
        cases bad : LinkEffect.isInvalidEthAddress .Ethernet mac with
        | true => exact .inl ⟨bad, LinkHardware.set_hardware_addr_ethernet_invalid lm.mem s mac is bad⟩
        | false =>
          have ran := LinkHardware.set_hardware_addr_ethernet_valid lm.mem s mac is bad
          exact .inr ⟨station_individual bad, bad, ran, kind.station mac _ rfl rel.1, rel.2.1,
            ⟨.set_hardware_addr rel.2.2.1.called ran, rel.2.2.1.device_mtu⟩, rel.2.2.2⟩
  learn := by
    intro limit s t l h address mac rel
    obtain ⟨merged, s', ran, learned⟩ := rel.2.2.1.called.learned t address mac
    rw [Machines.callNow_of_lt rel.2.2.2] at learned
    obtain ⟨open_, keeps⟩ := limited_learn_neighbour core.num.Usize.MAX ran
    have after := kind.learn rel.1 rel.2.2.2 (s' := LinkLayerTop.limited core.num.Usize.MAX s') open_
    have settled : Settled mtu config s' :=
      ⟨.learn rel.2.2.1.called ran, (congrArg (·.1.1) (held_of_clockParts (merge_clockParts (LinkEffect.merge_of_learn ran)))).trans
        rel.2.2.1.device_mtu⟩
    refine ⟨merged, s', ran, learned, ?_⟩
    cases medium with
    | Ip => exact ⟨after, keeps.trans rel.2.1, settled, rel.2.2.2⟩
    | Ethernet =>
      refine after.imp (fun same => ?_) fun ⟨forgot, lost, after⟩ =>
        ⟨forgot, lost, after, keeps.trans rel.2.1, settled, rel.2.2.2⟩
      exact (seen_without_limit limit).same (keeps.trans rel.2.1) rel.2.1 same

end LinkInUse
