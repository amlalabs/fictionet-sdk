import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Pull
import LinkLayer.Top.Form.Ethernet.SettingsOnTime
import StackProofs.Top.Glue.PollPublicTimed

/-! # The settings a call logs at Link are on the clock of the call, on any medium -/

open Aeneas Aeneas.Std fictionet_core
open Machines Machines.Calls LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicBase.settings_stamped {p : PublicProfile} (base : PublicBase p) {s s' : StackDriven.LinkState}
    {l es : List LinkConfigEv} {h h' : List PollLinkEv} {T : U64} (before : base.link.Rel₁ s l h)
    (after : base.link.Rel₁ s' (l ++ es) h') (settings : ∀ e ∈ es, SettingAt (base.link.r₁.clock l T) e) :
    Stamped base.link.r₁ l T (l ++ es) := by
  rw [base.linkRfc] at settings ⊢
  rw [base.linkRel] at before after
  refine ⟨es, rfl, settings_at settings, ?_⟩
  unfold configuredLinkRelForMedium at before after
  generalize base.medium = medium at before after
  cases medium with
  | Ip => exact after.1.onTime _ _
  | Ethernet =>
    dsimp only at before after
    split at before <;> rename_i size
    · rw [ite_eq_left size] at after
      exact before.1.onTime_settings after.1 (Nat.le_max_right _ _) settings
    · rw [ite_eq_right size] at after
      exact after.1.onTime _ _

#print axioms PublicBase.settings_stamped

end StackGlue.Poll
