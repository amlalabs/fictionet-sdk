import LinkLayer.Top.Form.StartTick
import LinkLayer.Step.DisabledV6Eth.Tick
import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Form.Setters.Clock
import LinkLayer.Top.Form.Setters.Keeps

/-! # Ethernet without IPv6 while the stack's clock is ahead of the Link's

A poll with nothing due leaves the Link's clock where it was, and the next direct call of the stack
comes at the stack's clock. `DisabledV6EthClockRel` is `DisabledV6EthConfigRel` of the Link moved to that
clock, as `LinkClockRel` is for Ethernet with IPv6. The first call that moves the Link's clock to it or
past it gives the same answer and the same Link as from there. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth LinkDriven LinkEffect

set_option autoImplicit false

namespace LinkLayerForm

/-- The relation of the same Link at a later clock, for the whole range of the facade's clock. -/
theorem DisabledV6EthConfigRel.tick_to {c₀ : _root_.Link.Calls.Config} {s : ArrayLink}
    {later : U64} {l : List LinkConfigEv} {h : LinkCrossed} (rel : DisabledV6EthConfigRel c₀ s l h)
    (le : s.now.val ≤ later.val) (cap : later.val < U64.max) :
    ∃ ticks : List _root_.Link.Calls.Ev, (OnlyTime later.val ticks ∧ .tick later.val ∈ ticks) ∧
      DisabledV6EthConfigRel c₀ { s with now := later } (l ++ ticks.map LinkConfigEv.normal) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨ticks, q, _, value, _, _, runs, silent, _, _, _, inv, just⟩ := disabled_tick body.inv later
  have clock : (if callNow later > s.now then callNow later else s.now) = later :=
    UScalar.eq_of_val_eq (by rw [value]; omega)
  rw [clock] at inv just
  have none_ : ∀ {β : Type} (f : _root_.Link.Calls.Ev → List β), (∀ e ∈ ticks, f e = []) → ticks.flatMap f = [] :=
    fun f all => List.flatMap_eq_nil_iff.mpr all
  have after := body.extend_normal (xs := []) runs
    (by rw [none_ _ fun e found => (silent e found).1]; rfl)
    (by rw [none_ _ fun e found => (silent e found).2.1]; rfl)
    (by rw [none_ _ fun e found => (silent e found).2.2.1]; exact .nil)
    (by rw [none_ _ fun e found => (silent e found).2.2.2.1]; exact .nil)
    inv
  rw [List.append_nil] at after
  exact ⟨ticks, just, _, after⟩

theorem DisabledV6EthConfigRel.now_lt_max {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {l : List LinkConfigEv}
    {h : LinkCrossed} (rel : DisabledV6EthConfigRel c₀ s l h) : s.now.val < U64.max := by
  obtain ⟨_, body⟩ := rel
  exact body.inv.now_lt_max

/-- A later time is a step of the link's log, by events of its own form. -/
theorem DisabledV6EthConfigRel.clock_step_normal {c₀ : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : DisabledV6EthConfigRel c₀ s l h) (now : U64) :
    ∃ es, DisabledV6EthConfigRel c₀ (advancedLink s now) (l ++ es) h ∧ ∀ e ∈ es, ∃ ev, e = LinkConfigEv.normal ev := by
  have below := rel.now_lt_max
  have value := advancedNow_val s.now now
  obtain ⟨_, _, after⟩ := rel.tick_to (later := advancedNow s.now now) (by omega) (by omega)
  exact ⟨_, after, linkEvents_map_normal _⟩

/-- The Link at its own clock, and the relation of the same Link at `targetClock`. -/
structure DisabledV6EthClockRel (c₀ : _root_.Link.Calls.Config) (s : ArrayLink) (targetClock : U64)
    (l : List LinkConfigEv) (h : LinkCrossed) : Prop where
  clock_le : s.now.val ≤ targetClock.val
  at_target : DisabledV6EthConfigRel c₀ { s with now := targetClock } l h

namespace DisabledV6EthClockRel

variable {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {t : U64} {l : List LinkConfigEv}
  {h : LinkCrossed}

theorem of_configRel (rel : DisabledV6EthConfigRel c₀ s l h) : DisabledV6EthClockRel c₀ s s.now l h :=
  ⟨Nat.le_refl _, by cases s; exact rel⟩

theorem to_configRel (rel : DisabledV6EthClockRel c₀ s t l h) (same : s.now = t) :
    DisabledV6EthConfigRel c₀ s l h := by
  have whole : ({ s with now := t } : ArrayLink) = s := by rw [← same]
  exact whole ▸ rel.at_target

private theorem small (rel : DisabledV6EthClockRel c₀ s t l h) :
    s.nd.own_len.val ≤ 4 ∧ s.owed_start.val < 8 ∧ s.owed_len.val ≤ 8 := by
  obtain ⟨_, body⟩ := rel.at_target
  have shadow := body.inv.shadow
  have own : s.nd.own_len = 0#usize := body.inv.nd_empty.own_len_zero
  exact ⟨by rw [own]; exact Nat.zero_le _, shadow.owed_start_lt, shadow.owed_len_le⟩

theorem address4_step (rel : DisabledV6EthClockRel c₀ s t l h)
    (request : fictionet_interface_packets.Address4Request) :
    ∃ next, Link.address4 Mem s request = ok next ∧
      DisabledV6EthClockRel c₀ next t (l ++ [.directAddress4 (readAddress4Request request)]) h ∧
      next.now = s.now := by
  obtain ⟨_, run, after⟩ := rel.at_target.address4_step request
  obtain ⟨next, native, rfl⟩ := (link_address4_with_now s t request _).mp run
  have clock := (link_address4_native_frame native).2.1
  exact ⟨next, native, ⟨by rw [clock]; exact rel.clock_le, after⟩, clock⟩

/-- Without `spaced` it is false (`PollEntryLinkClockUnspaced`). -/
theorem set_ipv4_broadcasts_step (rel : DisabledV6EthClockRel c₀ s t l h)
    (spaced : s.now.val < t.val → EmptySpaced s) (addresses : Slice U32) :
    ∃ next, Link.set_ipv4_broadcasts Mem s addresses = ok next ∧
      DisabledV6EthClockRel c₀ next t (l ++ [.directSetIpv4Broadcasts
        ((addresses.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h ∧ next.now = s.now := by
  obtain ⟨next, native, after⟩ :=
    rel.at_target.set_ipv4_broadcasts_step_at (clock := s.now) rel.clock_le spaced addresses
  have native : Link.set_ipv4_broadcasts Mem s addresses = ok next := native
  have clock := (link_set_ipv4_broadcasts_keeps_parts native).2.1
  exact ⟨next, native, ⟨by rw [clock]; exact rel.clock_le, after⟩, clock⟩

/-- A request for an IPv6 address leaves the Link as it was, at any clock. -/
theorem request6_run (rel : DisabledV6EthClockRel c₀ s t l h) (now : U64)
    (request : fictionet_interface_packets.AddressRequest) : discovery.Link.request Mem s now request = ok s := by
  obtain ⟨own, start, len⟩ := rel.small
  obtain ⟨next, run, same⟩ :=
    (link_request6_with_now s t now request _ own start len).mp (rel.at_target.request6_step now request).1
  have clock : next.now = s.now := (request6_keeps run).1.2.1
  have back : { next with now := s.now } = s :=
    (congrArg (fun x : ArrayLink => { x with now := s.now }) same).symm
  rw [← clock] at back
  rw [run]
  exact congrArg ok back

theorem request6_step (rel : DisabledV6EthClockRel c₀ s t l h) (now : U64)
    (request : fictionet_interface_packets.AddressRequest) :
    DisabledV6EthClockRel c₀ s t (l ++ [.directRequest6 t.val (readAddressRequest request) [] []]) h :=
  ⟨rel.clock_le, (rel.at_target.request6_step now request).2⟩

/-- Time passes with no call. -/
theorem later {later : U64} (rel : DisabledV6EthClockRel c₀ s t l h)
    (le : t.val ≤ later.val) (cap : later.val < U64.max) :
    ∃ ticks : List _root_.Link.Calls.Ev, (OnlyTime later.val ticks ∧ .tick later.val ∈ ticks) ∧
      DisabledV6EthClockRel c₀ s later (l ++ ticks.map LinkConfigEv.normal) h := by
  obtain ⟨ticks, just, after⟩ := rel.at_target.tick_to le cap
  exact ⟨ticks, just, rel.clock_le.trans le, after⟩

/-- The shadow clock moves over the same native ARP rows, preserving the reached record. -/
theorem later_with_arp_table {later : U64} (rel : DisabledV6EthClockRel c₀ s t l h)
    (le : t.val ≤ later.val)
    (cap : later.val < U64.max) :
    ∃ ticks : List _root_.Link.Calls.Ev, (OnlyTime later.val ticks ∧ .tick later.val ∈ ticks) ∧
      DisabledV6EthClockRel c₀ s later (l ++ ticks.map LinkConfigEv.normal) h ∧
      (LinkArpTableHeld c₀ { s with now := t } l →
        LinkArpTableHeld c₀ { s with now := later } (l ++ ticks.map LinkConfigEv.normal)) := by
  obtain ⟨ticks, just, next⟩ := rel.later le cap
  have prior := rel.at_target.choose_spec
  have after := next.at_target.choose_spec
  obtain ⟨other, observed, subset⟩ := linkConfigRuns_onlyTime_table just.1 after.runs
  rw [(linkConfigRuns_agree observed prior.runs).2.arp_eq] at subset
  refine ⟨ticks, just, next, fun held => ⟨_, after.runs, ?_⟩⟩
  have covered := prior.inv.shadow.arp_table_held_of_fresh_sublist
    (recorded := held.read prior.runs)
    (returned := after.inv.shadow) rfl rfl subset after.inv.fresh cap
  exact covered

/-- The same tick and expiry log keeps the table and request facts when IPv6 is disabled. -/
theorem later_with_arp_record {later : U64} (rel : DisabledV6EthClockRel c₀ s t l h)
    (le : t.val ≤ later.val) (cap : later.val < U64.max) :
    ∃ ticks : List _root_.Link.Calls.Ev, (OnlyTime later.val ticks ∧ .tick later.val ∈ ticks) ∧
      DisabledV6EthClockRel c₀ s later (l ++ ticks.map LinkConfigEv.normal) h ∧
      (LinkArpRecord c₀ { s with now := t } l →
        LinkArpRecord c₀ { s with now := later } (l ++ ticks.map LinkConfigEv.normal)) := by
  obtain ⟨ticks, just, next, table⟩ := rel.later_with_arp_table le cap
  exact ⟨ticks, just, next, fun record => ⟨table record.1,
    record.2.after_time rfl just.1 next.at_target.choose_spec.runs⟩⟩

end DisabledV6EthClockRel

end LinkLayerForm
