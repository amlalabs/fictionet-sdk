import LinkLayer.Top.Form.EventSetting
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLower

/-! # Link's own events set nothing

IP hands Link frames, and calls it never. So no event of Link's own form gives or takes an address: the stack's direct
calls do. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerForm Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- What IP hands Link is no call. -/
theorem link_uncalled {link : List PollLinkEv} {ip : List IpEv} (linked : LinkedRecords link ip) :
    ∀ x ∈ link, ∀ q, x ≠ .above (.call q) := by
  rintro _ here q rfl
  have asked : Asked.call q ∈ aboves link := List.mem_filterMap.mpr ⟨_, here, rfl⟩
  rw [linked.down] at asked
  obtain ⟨item, _, same⟩ := List.mem_map.mp asked
  cases item <;> cases same

/-- **No event of Link's own form is a setting.** -/
theorem PublicReached.link_own_sets_nothing {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) {own : _root_.Link.Calls.Ev} (logged : .normal own ∈ m.linkLog) :
    ¬ (LinkConfigEv.normal own).IsSetting := fun set =>
  have kept := m.base.linkRfc ▸ reached.lower.lower.kept.1
  have ⟨q, called, _⟩ := linkConfigAbove_setting_called kept.above _ logged ⟨own, rfl⟩ set
  link_uncalled reached.crossed.lower.linked _ called q rfl

#print axioms PublicReached.link_own_sets_nothing

end StackGlue.Poll
