import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollLinkClockLawsUnlimited
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkPacks
import StackProofs.Top.Glue.PollEntryDisabledV6LinkClock

/-! The staged clock laws of the Link relation of each medium. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

open LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The laws of one relation, read as those of an equal one. -/
def LinkStagedClockLaws.cast {R MB : Usize} {E : Type} {Rel Rel' : lm.State → List E → List PollLinkEv → Prop}
    (laws : LinkStagedClockLaws lm R MB Rel) (same : Rel = Rel') : LinkStagedClockLaws lm R MB Rel' := same ▸ laws

theorem LinkStagedClockLaws.cast_stage {R MB : Usize} {E : Type}
    {Rel Rel' : lm.State → List E → List PollLinkEv → Prop} (laws : LinkStagedClockLaws lm R MB Rel)
    (same : Rel = Rel') : (laws.cast same).Stage = laws.Stage := by
  cases same; rfl

/-- All constructor-selected Link relations admit native configuration, using
the staged clock laws on Ethernet, with IPv6 or without it, and the direct laws on bare IP. -/
def configuredLinkStagedClockLaws (lm : _root_.Link.Calls.LinkMemory) (R MB : Usize) (cfg : _root_.Link.Calls.Config)
    (deviceMtu : U32) (medium : fictionet_layer_link.Medium) (ahead : Prop := False) :
    LinkStagedClockLaws lm R MB (configuredLinkLogRelForMedium cfg deviceMtu medium ahead) :=
  match medium with
  | .Ip => (linkStagedClockLaws_of_direct lm R MB fun related _ returned => by
      obtain ⟨events, kept, _⟩ := stack_configure_link_preserves_bareIpConfigRel returned related
      exact ⟨events, kept⟩).unlimited fun _ _ => rfl
  | .Ethernet =>
    if ipv6 : 1280 ≤ deviceMtu.val then
      ((linkStagedClockLaws_of_ethernetClock lm R MB cfg).unlimited fun _ _ => rfl).cast (ite_eq_left ipv6).symm
    else
      ((linkStagedClockLaws_of_disabledV6Clock lm R MB cfg).unlimited fun _ _ => rfl).cast (ite_eq_right ipv6).symm

/-- What the laws keep between calls, on Ethernet with IPv6. -/
theorem configuredLinkStage_ethernet {R MB : Usize} {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {ahead : Prop}
    (ipv6 : 1280 ≤ deviceMtu.val) :
    (configuredLinkStagedClockLaws lm R MB cfg deviceMtu .Ethernet ahead).Stage =
      fun link clock l h => LinkClockRel cfg link clock l h ∧
        link.receive_limit = core.num.Usize.MAX := by
  unfold configuredLinkStagedClockLaws
  simp only [ipv6, ↓reduceDIte]
  exact LinkStagedClockLaws.cast_stage _ _

/-- The same without IPv6. -/
theorem configuredLinkStage_disabledV6 {R MB : Usize} {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {ahead : Prop}
    (off : ¬ 1280 ≤ deviceMtu.val) :
    (configuredLinkStagedClockLaws lm R MB cfg deviceMtu .Ethernet ahead).Stage =
      fun link clock l h => DisabledV6EthClockRel cfg link clock l h ∧
        link.receive_limit = core.num.Usize.MAX := by
  unfold configuredLinkStagedClockLaws
  simp only [off, ↓reduceDIte]
  exact LinkStagedClockLaws.cast_stage _ _

end StackGlue.Poll
