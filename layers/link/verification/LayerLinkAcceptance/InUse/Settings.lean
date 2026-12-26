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

variable {medium : Medium} {mtu : U32} {c₀ : _root_.Link.Calls.Config}
  {Base : ArrayLink → List LinkConfigEv → LinkCrossed → Prop}
  {Behind : ArrayLink → U64 → List LinkConfigEv → LinkCrossed → Prop}

/-- With its limit taken away the link is one that calls lead to as well. -/
private theorem Settled.unlimited {mtu : U32} {config : memory.Config} {s : ArrayLink} (settled : Settled mtu config s) :
    LinkCalled config True (unboundedReceive s) :=
  settled.called.set_receive_limit (limit := core.num.Usize.MAX) rfl

/-- `arrive` returns for every frame, longer than the limit or not. -/
private theorem Kind.arrive_returns (kind : Kind medium mtu c₀ Base Behind) {config : memory.Config} {limit : Usize} {s : ArrayLink}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : related Base mtu config limit s l h) (now : U64)
    (frame : Received) : ∃ res, linkTakes.arrive s now frame = ok res := by
  by_cases fits : frame.bytes.length ≤ limit.val
  · obtain ⟨answer, s', ran, _⟩ := (kind.meets_limited limit).arrive now frame rel fits
    exact ⟨_, ran⟩
  · obtain ⟨s', _, ran, _⟩ := kind.limited now frame rel (Nat.not_le.mp fits)
    exact ⟨_, ran⟩

theorem Kind.settings (kind : Kind medium mtu c₀ Base Behind) (config : memory.Config)
    (four : config.addresses.val ≤ 4) :
    Settings c₀ shipped config medium mtu (related Base mtu config)
      (ahead Behind mtu config) where
  here := kind.at_clock
  later := by
    intro limit s t l h now rel le cap
    obtain ⟨ticks, one_time, after⟩ := kind.later now rel.1 le cap
    exact ⟨_, justTime_of_only one_time (Nat.le_refl _), after, rel.2⟩
  advance := by
    intro limit s t l h now rel le
    obtain ⟨ran, events, one_time, after⟩ := kind.tell rel le
    have behind := Nat.le_trans (kind.clock rel.1 :) le
    refine ⟨_, events, ran, rfl, one_time, after, fun is => ⟨fun frame => ?_, ReachedClock.prepare behind (Nat.le_refl _),
      LinkEffect.pull_told Mem behind⟩, LinkEffect.wake_told Mem behind⟩
    obtain ⟨res, told⟩ := kind.arrive_returns after now frame
    exact (ReachedClock.arrive (s := s) behind (Nat.le_refl _) ((kind.behind_medium rel.1 :).trans is) told).trans told.symm
  bare is rel := ⟨⟨kind.bare is rel.1, rel.2.1⟩, rel.2.2⟩
  set_receive_limit := by
    intro limit s t l h limit' rel
    have ran : Link.set_receive_limit Mem s limit' = ok { s with receive_limit := limit' } := rfl
    exact ⟨_, ran, rfl, rel.1, rfl, .set_receive_limit rel.2.2.called ran, rel.2.2.device_mtu⟩
  address4 := by
    intro limit s t l h request rel
    obtain ⟨x, ran, clock, after⟩ := kind.address4 request rel.1
    obtain ⟨s', own, rfl, keeps⟩ := lift_link (call := (Link.address4 Mem · request)) (address4_kept Mem request) ran
    exact ⟨s', own, clock, after, keeps.trans rel.2.1,
      rel.2.2.after (.address4 · own) fun K old => K.step old (address4_step_kept own) id⟩
  set_ipv4_broadcasts := by
    intro limit s t l h broadcasts rel
    obtain ⟨x, ran, clock, after⟩ := kind.broadcasts broadcasts rel.1 rel.2.2.unlimited
    obtain ⟨s', own, rfl, keeps⟩ := lift_link (call := (Link.set_ipv4_broadcasts Mem · broadcasts))
      (set_ipv4_broadcasts_kept Mem broadcasts) ran
    have room : min (unboundedReceive s).broadcasts_capacity.val 4 = config.addresses.val := by
      rw [show (unboundedReceive s).broadcasts_capacity = config.addresses from rel.2.2.called.places.1]
      exact Nat.min_eq_left four
    rw [room] at after
    exact ⟨s', own, clock, after, keeps.trans rel.2.1,
      .set_ipv4_broadcasts rel.2.2.called own,
      (congrArg (·.1) (set_ipv4_broadcasts_settings own).2).trans rel.2.2.device_mtu⟩
  request := by
    intro limit s t l h request rel
    obtain ⟨x, time, addresses, reports, events, ran, clock, starts, early, on, after⟩ := kind.request request rel.1
    obtain ⟨s', own, rfl, keeps⟩ := lift_link (call := (discovery.Link.request Mem · t request))
      (request_kept Mem t request) ran
    exact ⟨s', time, addresses, reports, events, own, clock, starts, early, on, after,
      keeps.trans rel.2.1,
      rel.2.2.after (.request · own) fun K old => K.step old (request_step_kept own)⟩
  set_hardware_addr := by
    intro limit s t l h address rel
    have is : s.medium = medium := (kind.behind_medium rel.1 :)
    cases medium with
    | Ip =>
      cases address with
      | none => exact LinkHardware.set_hardware_addr_ip_none Mem s is
      | some mac => exact LinkHardware.set_hardware_addr_ip_some Mem s mac is
    | Ethernet =>
      cases address with
      | none => exact LinkHardware.set_hardware_addr_ethernet_none Mem s is
      | some mac =>
        cases bad : LinkEffect.isInvalidEthAddress .Ethernet mac with
        | true => exact .inl ⟨bad, LinkHardware.set_hardware_addr_ethernet_invalid Mem s mac is bad⟩
        | false =>
          have ran := LinkHardware.set_hardware_addr_ethernet_valid Mem s mac is bad
          exact .inr ⟨station_individual bad, bad, ran, kind.station mac _ rfl rel.1, rel.2.1,
            .set_hardware_addr rel.2.2.called ran, rel.2.2.device_mtu⟩
  learn := by
    intro limit s t l h address mac rel
    obtain ⟨merged, s', ran, learned⟩ := rel.2.2.called.learned t address mac
    obtain ⟨open_, keeps⟩ := unbounded_receive_learn_neighbour core.num.Usize.MAX ran
    have after := kind.learn rel.1 (s' := unboundedReceive s') open_
    have settled : Settled mtu config s' :=
      ⟨.learn rel.2.2.called ran, (congrArg (·.1.1) (held_of_clockParts (learn_clockParts ran))).trans rel.2.2.device_mtu⟩
    refine ⟨merged, s', ran, learned, ?_⟩
    cases medium with
    | Ip => exact ⟨after, keeps.trans rel.2.1, settled⟩
    | Ethernet =>
      refine after.imp (fun same => ?_) fun after => ⟨after, keeps.trans rel.2.1, settled⟩
      exact (seen_without_limit limit).same (keeps.trans rel.2.1) rel.2.1 same

end LinkInUse
