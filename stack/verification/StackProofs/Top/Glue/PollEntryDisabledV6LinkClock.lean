import StackProofs.Top.Glue.PollConfigureDisabledV6Link
import StackProofs.Top.Glue.PollEntryLinkClockNative
import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedKeepsRx

/-! # Ethernet without IPv6 while the stack's clock is ahead of the Link's

A poll with nothing due leaves the Link's clock where it was, and the next direct call of the stack
comes at the stack's clock. `DisabledV6EthClockRel` is `DisabledV6EthConfigRel` of the Link moved to that
clock, as `LinkClockRel` is for Ethernet with IPv6. The first call that moves the Link's clock to it or
past it gives the same answer and the same Link as from there. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth LinkDriven LinkEffect
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-- The Link at its own clock, and the relation of the same Link at `targetClock`. -/
structure DisabledV6EthClockRel (c₀ : _root_.Link.Calls.Config) (s : StackDriven.LinkState) (targetClock : U64)
    (l : List LinkConfigEv) (h : LinkCrossed) : Prop where
  clock_le : s.now.val ≤ targetClock.val
  at_target : DisabledV6EthConfigRel c₀ { s with now := targetClock } l h

namespace DisabledV6EthClockRel

variable {c₀ : _root_.Link.Calls.Config} {s : StackDriven.LinkState} {t : U64} {l : List LinkConfigEv}
  {h : LinkCrossed}

theorem of_configRel (rel : DisabledV6EthConfigRel c₀ s l h) : DisabledV6EthClockRel c₀ s s.now l h :=
  ⟨Nat.le_refl _, by cases s; exact rel⟩

theorem to_configRel (rel : DisabledV6EthClockRel c₀ s t l h) (same : s.now = t) :
    DisabledV6EthConfigRel c₀ s l h := by
  have whole : ({ s with now := t } : StackDriven.LinkState) = s := by rw [← same]
  exact whole ▸ rel.at_target

private theorem small (rel : DisabledV6EthClockRel c₀ s t l h) :
    s.nd.own_len.val ≤ 4 ∧ s.owed_start.val < 8 ∧ s.owed_len.val ≤ 8 := by
  obtain ⟨_, body⟩ := rel.at_target
  have shadow := body.inv.shadow
  have own : s.nd.own_len = 0#usize := body.inv.nd_empty.own_len_zero
  exact ⟨by rw [own]; exact Nat.zero_le _, shadow.owed_start_lt, shadow.owed_len_le⟩

theorem address4_step (rel : DisabledV6EthClockRel c₀ s t l h)
    (request : fictionet_interface_packets.Address4Request) :
    ∃ next, Link.address4 StackEffect.Tx.linkMem s request = ok next ∧
      DisabledV6EthClockRel c₀ next t (l ++ [.directAddress4 (readAddress4Request request)]) h ∧
      next.now = s.now := by
  obtain ⟨_, run, after⟩ := rel.at_target.address4_step request
  obtain ⟨next, native, rfl⟩ := (link_address4_with_now s t request _).mp run
  have clock := (link_address4_native_frame native).2.1
  exact ⟨next, native, ⟨by rw [clock]; exact rel.clock_le, after⟩, clock⟩

/-- Without `spaced` it is false (`PollEntryLinkClockUnspaced`). -/
theorem set_ipv4_broadcasts_step (rel : DisabledV6EthClockRel c₀ s t l h)
    (spaced : s.now.val < t.val → EmptySpaced s) (addresses : Slice U32) :
    ∃ next event, Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s addresses = ok next ∧
      DisabledV6EthClockRel c₀ next t (l ++ [.directSetIpv4Broadcasts event]) h ∧ next.now = s.now := by
  obtain ⟨next, native, after⟩ := rel.at_target.set_ipv4_broadcasts_step_at (clock := s.now) rel.clock_le spaced addresses
  have clock := (link_set_ipv4_broadcasts_keeps_parts native).2.1
  exact ⟨next, _, native, ⟨by rw [clock]; exact rel.clock_le, after⟩, clock⟩

/-- A request for an IPv6 address leaves the Link as it was, at any clock. -/
theorem request6_run (rel : DisabledV6EthClockRel c₀ s t l h) (now : U64)
    (request : fictionet_interface_packets.AddressRequest) :
    discovery.Link.request StackEffect.Tx.linkMem s now request = ok s := by
  obtain ⟨own, start, len⟩ := rel.small
  obtain ⟨run, _⟩ := rel.at_target.request6_step now request
  obtain ⟨next, native, same⟩ := (link_request6_with_now s t now request _ own start len).mp run
  have clock : next.now = s.now := (StationKeeps.request_station_same native).2.2
  have whole : next = s := by
    have back := congrArg (fun link : StackDriven.LinkState => { link with now := s.now }) same
    dsimp only at back
    calc next = { next with now := s.now } := by rw [← clock]
      _ = s := back.symm
  rw [whole] at native
  exact native

theorem request6_step (rel : DisabledV6EthClockRel c₀ s t l h) (now : U64)
    (request : fictionet_interface_packets.AddressRequest) :
    DisabledV6EthClockRel c₀ s t (l ++ [.directRequest6 t.val (readAddressRequest request) [] []]) h :=
  ⟨rel.clock_le, (rel.at_target.request6_step now request).2⟩

end DisabledV6EthClockRel

/-- `Stack.configure` keeps the relation at the same later clock, and the Link's own. Without `spaced` it is false
(`PollConfigureLinkUnspaced`). -/
theorem stack_configure_link_preserves_disabledV6EthClockRel {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing} {t : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (run : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (rel : DisabledV6EthClockRel c₀ self.link t l h)
    (spaced : self.link.now.val < t.val → EmptySpaced self.link) :
    ∃ more, DisabledV6EthClockRel c₀ out.link t (l ++ more) h ∧ out.link.now = self.link.now := by
  obtain ⟨stages⟩ := Stack_configure_native_stages run
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  obtain ⟨one, ⟨rel, clock, _⟩, _⟩ := calls.replay_withdrawn (time := t)
    (Rel := fun s l => DisabledV6EthClockRel c₀ s t l h ∧ s.now = self.link.now ∧
      (self.link.now.val < t.val → EmptySpaced s))
    (fun request ⟨rel, clock, spaced⟩ => by
      obtain ⟨next, native, after, kept⟩ := rel.address4_step request
      exact ⟨next, _, native, ⟨after, kept.trans clock, fun behind => (spaced behind).address4 native⟩, rfl⟩)
    (fun addresses ⟨rel, clock, spaced⟩ => by
      obtain ⟨next, _, native, after, kept⟩ := rel.set_ipv4_broadcasts_step (by rwa [clock]) addresses
      exact ⟨next, _, native, ⟨after, kept.trans clock, fun behind => (spaced behind).set_ipv4_broadcasts native⟩, rfl⟩)
    (fun address rel => ⟨_, _, rel.1.request6_run self.last_now (.Withdraw address),
      ⟨rel.1.request6_step self.last_now (.Withdraw address), rel.2⟩, rfl⟩)
    ⟨rel, rfl, spaced⟩
  obtain ⟨two, ⟨rel, _⟩, _⟩ := calls.installs.replay (time := t)
    (Rel := fun s l => DisabledV6EthClockRel c₀ s t l h ∧ s.now = self.link.now)
    (fun address rel => ⟨_, _, rel.1.request6_run self.last_now (.Install address false none none),
      ⟨rel.1.request6_step self.last_now (.Install address false none none), rel.2⟩, rfl⟩)
    ⟨rel, clock⟩
  refine ⟨one ++ two, ?_, stages.linkStable.2.1⟩
  rw [stages.returned_layers.1]
  simpa [List.append_assoc] using rel

/-- The staged laws of a Link without IPv6 whose clock may be behind the stack's. The bridges are those of
`linkStagedClockLaws_of_ethernetClock`: they read the medium and the two clocks. -/
def linkStagedClockLaws_of_disabledV6Clock (R MB : Usize) (c₀ : _root_.Link.Calls.Config) :
    LinkStagedClockLaws R MB (DisabledV6EthConfigRel c₀) where
  Stage link t l h := DisabledV6EthClockRel c₀ link t l h ∧ EmptySpaced link
  atTarget link t := { link with now := t }
  of_rel rel := ⟨.of_configRel rel, rel.emptySpaced⟩
  to_rel stage := stage.1.to_configRel
  at_target stage := stage.1.at_target
  clock_le stage := stage.1.clock_le
  atTarget_clock _ := rfl
  atTarget_fields _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  configure_batch := by
    intro before out addrs4 addrs4Len addrs6 addrs6Len routing t₀ g h ⟨rel, spaced⟩ early _ run
    obtain ⟨more, after, _⟩ := stack_configure_link_preserves_disabledV6EthClockRel run rel fun _ => spaced
    exact ⟨t₀, more, by rw [(stack_configure_factor run).2.2.2.2]; exact early,
      after, stack_configure_emptySpaced run spaced⟩
  arrive_bridge := by
    intro link t now g h below hrel hreach
    have hle := hrel.1.clock_le
    have hmed : link.medium = .Ethernet := (disabledV6EthConfigRel_readback hrel.1.at_target).1
    have hreach_call : t.val ≤ (Machines.callNow (Machines.callNow now)).val := by
      rw [LinkLayerState.callNow_callNow]; exact hreach
    have hadv1 : LinkEffect.advancedNow link.now (Machines.callNow now) =
        Machines.callNow (Machines.callNow now) := by
      apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
    have hadv2 : LinkEffect.advancedNow t (Machines.callNow now) =
        Machines.callNow (Machines.callNow now) := by
      apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
    have hadvEq : Link.advance Mem { link with medium := .Ethernet } (Machines.callNow now) =
        Link.advance Mem { { link with now := t } with medium := .Ethernet } (Machines.callNow now) := by
      rw [LinkEffect.advance_eq, LinkEffect.advance_eq]
      simp only [LinkEffect.advancedLink, hadv1, hadv2]
    dsimp only [linkTakes,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    rw [Machines.call_time_eq, bind_ok, hmed]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have hmed_t : ({ { link with now := t } with medium := .Ethernet } : StackDriven.LinkState) =
        { { link with medium := .Ethernet } with now := t } := rfl
    rw [hmed_t, hadvEq]
  pull_bridge := by
    intro link t now g h hrel hreach
    have hle := hrel.1.clock_le
    by_cases hfast : link.owed_up_len = 0#usize ∧ now < link.due ∧ now < link.arp_due
    · left
      have hcond : ((link.owed_up_len = 0#usize) && (now < link.due) && (now < link.arp_due)) = true := by
        simp [hfast.1, hfast.2.1, hfast.2.2]
      dsimp only [linkTakes,
        Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
      unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      simp only [hcond, ↓reduceIte]
    · right
      have hcf : ((link.owed_up_len = 0#usize) && (now < link.due) && (now < link.arp_due)) = false := by
        cases hc : ((link.owed_up_len = 0#usize) && (now < link.due) && (now < link.arp_due))
        · rfl
        · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hfast ⟨hc.1.1, hc.1.2, hc.2⟩
      have hadv1 : LinkEffect.advancedNow link.now now = Machines.callNow now := by
        apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
      have hadv2 : LinkEffect.advancedNow t now = Machines.callNow now := by
        apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
      have hadvEq : Link.advance Mem link now = Link.advance Mem { link with now := t } now := by
        rw [LinkEffect.advance_eq, LinkEffect.advance_eq]
        simp only [LinkEffect.advancedLink, hadv1, hadv2]
      have hPull1 : linkTakes.pull link now = Link.pull_owed Mem link now := by
        dsimp only [linkTakes,
          Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
        unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hPull2 : linkTakes.pull { link with now := t } now = Link.pull_owed Mem { link with now := t } now := by
        dsimp only [linkTakes,
          Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
        unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      rw [hPull1, hPull2]
      unfold Link.pull_owed
      rw [hadvEq]
  prepare_bridge := by
    intro link t now g h hrel hreach
    have hle := hrel.1.clock_le
    have hadv1 : LinkEffect.advancedNow link.now now = Machines.callNow now := by
      apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
    have hadv2 : LinkEffect.advancedNow t now = Machines.callNow now := by
      apply UScalar.eq_of_val_eq; rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]; omega
    have hadvEq : Link.advance Mem link now = Link.advance Mem { link with now := t } now := by
      rw [LinkEffect.advance_eq, LinkEffect.advance_eq]
      simp only [LinkEffect.advancedLink, hadv1, hadv2]
    dsimp only [linkLayer, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal]
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    rw [hadvEq]
  prepare_lower_bridge := fun rel hreach =>
    stack_prepare_lower_eq_at_link_target _ rel.1.clock_le hreach

#print axioms DisabledV6EthClockRel.request6_run
#print axioms stack_configure_link_preserves_disabledV6EthClockRel
#print axioms linkStagedClockLaws_of_disabledV6Clock

end StackGlue.Poll
