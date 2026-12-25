import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import LinkLayer.Top.Form.DisabledV6.Clock

/-! # The stack's calls on Ethernet under MTU 1280, with the stack's clock ahead of the link's -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth LinkDriven LinkEffect
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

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
      obtain ⟨next, native, after, kept⟩ := rel.set_ipv4_broadcasts_step (by rwa [clock]) addresses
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
  atTarget_rows _ := rfl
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

end StackGlue.Poll
