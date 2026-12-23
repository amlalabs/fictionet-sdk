import StackProofs.Top.Glue.PollConfiguredEvolvingBatchLaws

/-! # Link's `want` while its clock is still behind

After a configuration the native Link clock can be behind the time its
history has reached. `want` moves the clock first, so it answers as the Link
at that time does. This holds for each of the Link relations in use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (linkTakes)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

variable {R MB : Usize} {E : Type}

/-- `want` from a Link behind its history is `want` from that Link moved to
the time of its history. -/
def LinkStagedWant {Rel : StackDriven.LinkState → List E → List PollLinkEv → Prop}
    (laws : LinkStagedClockLaws R MB Rel) : Prop :=
  ∀ {link : StackDriven.LinkState} {target now : U64} {l : List E} {h : List PollLinkEv}
    (hop : fictionet_interface_packets.Frame U32),
    laws.Stage link target l h → target.val ≤ (Machines.callNow now).val →
    linkTakes.LayerInst.want link now hop = linkTakes.LayerInst.want (laws.atTarget link target) now hop

/-- The law reads the Link relation only through its name. -/
private theorem LinkStagedWant.cast {Rel Rel' : StackDriven.LinkState → List E → List PollLinkEv → Prop}
    {laws : LinkStagedClockLaws R MB Rel} (wants : LinkStagedWant laws) (same : Rel = Rel') :
    LinkStagedWant (laws.cast same) := by
  subst same
  exact wants

/-- On Ethernet `want` moves the clock first, so a clock behind its history does not show. -/
private theorem ethernet_want_at_target {link : StackDriven.LinkState} {target now : U64}
    (hop : fictionet_interface_packets.Frame U32) (medium : link.medium = .Ethernet)
    (behind : link.now.val ≤ target.val) (reached : target.val ≤ (Machines.callNow now).val) :
    linkTakes.LayerInst.want link now hop = linkTakes.LayerInst.want { link with now := target } now hop := by
  have moved : ∀ t : U64, t.val ≤ target.val →
      LinkEffect.advancedNow t now = Machines.callNow now := by
    intro t le
    apply UScalar.eq_of_val_eq
    rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]
    omega
  have first := moved link.now behind
  have second := moved target (Nat.le_refl _)
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      StackEffect.Tx.linkMem link now hop =
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      StackEffect.Tx.linkMem { link with now := target } now hop
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
  simp only [medium, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
    LinkEffect.advance_eq, LinkEffect.advancedLink, first, second]

theorem linkStagedWant_of_ethernetClock (c₀ : _root_.Link.Calls.Config) :
    LinkStagedWant (linkStagedClockLaws_of_ethernetClock R MB c₀) := by
  rintro link target now l h hop ⟨⟨_, body⟩, _⟩ reached
  exact ethernet_want_at_target hop body.at_target.inv.medium body.clock_le reached

/-- The same without IPv6. -/
theorem linkStagedWant_of_disabledV6Clock (c₀ : _root_.Link.Calls.Config) :
    LinkStagedWant (linkStagedClockLaws_of_disabledV6Clock R MB c₀) := fun hop stage reached =>
  ethernet_want_at_target hop (disabledV6EthConfigRel_readback stage.1.at_target).1 stage.1.clock_le reached

/-- The receive limit is no part of `want`. -/
private theorem LinkStagedWant.unlimited {Rel : StackDriven.LinkState → List E → List PollLinkEv → Prop}
    {laws : LinkStagedClockLaws R MB Rel} (wants : LinkStagedWant laws)
    (target : ∀ link t, (laws.atTarget link t).receive_limit = link.receive_limit) :
    LinkStagedWant (laws.unlimited target) :=
  fun hop stage reached => wants hop stage.1 reached

/-- Every Link relation the constructor selects. -/
theorem configuredLinkStagedWant (cfg : _root_.Link.Calls.Config) (deviceMtu : U32)
    (medium : fictionet_layer_link.Medium) :
    LinkStagedWant (configuredLinkStagedClockLaws R MB cfg deviceMtu medium) := by
  cases medium with
  | Ip => exact fun _ _ _ => rfl
  | Ethernet =>
    unfold configuredLinkStagedClockLaws
    by_cases ipv6 : 1280 ≤ deviceMtu.val
    · simp only [ipv6, ↓reduceDIte]
      exact LinkStagedWant.cast (LinkStagedWant.unlimited (linkStagedWant_of_ethernetClock cfg) fun _ _ => rfl)
        (ite_eq_left ipv6).symm
    · simp only [ipv6, ↓reduceDIte]
      exact LinkStagedWant.cast (LinkStagedWant.unlimited (linkStagedWant_of_disabledV6Clock cfg) fun _ _ => rfl)
        (ite_eq_right ipv6).symm

#print axioms linkStagedWant_of_disabledV6Clock
#print axioms linkStagedWant_of_ethernetClock
#print axioms configuredLinkStagedWant

end StackGlue.Poll
