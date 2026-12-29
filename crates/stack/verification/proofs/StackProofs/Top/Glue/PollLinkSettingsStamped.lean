import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Pull
import LinkLayer.Top.Form.Ethernet.SettingsOnTime
import StackProofs.Top.Glue.PollPublicOnClock

/-! # The settings a call logs at Link are on the clock of the call, on any medium -/

open Aeneas Aeneas.Std fictionet_core
open Machines Machines.Calls LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- No solicitation deferrals are required when the suffix has no IPv6 address request. -/
theorem requestsPutOff_of_no_request6 {c₀ : _root_.Link.Calls.Config} {t : Nat} {l es : List LinkConfigEv}
    (none_ : ∀ at_ rq own rep, .directRequest6 at_ rq own rep ∉ es) :
    RequestsPutOff c₀ t l es := fun _ at_ rq own rep _ heq =>
  (none_ at_ rq own rep (heq ▸ List.mem_append_right _ List.mem_cons_self)).elim

theorem PublicBase.settings_stamped {p : PublicProfile} (base : PublicBase p) {s s' : p.link.State}
    {l es : List LinkConfigEv} {h h' : List PollLinkEv} {T : U64} (before : base.link.Rel₁ s l h)
    (after : base.link.Rel₁ s' (l ++ es) h') (settings : ∀ e ∈ es, SettingAt (base.link.r₁.clock l T) e)
    (starts : RequestsPutOff base.linkCfg (base.link.r₁.clock l T) l es) :
    Stamped base.link.r₁ l T (l ++ es) := by
  rw [base.linkRfc] at settings starts ⊢
  rw [base.linkRel] at before after
  refine ⟨es, rfl, settings_at settings, ?_⟩
  unfold configuredLinkLogRelForMedium at before after
  generalize base.medium = medium at before after
  cases medium with
  | Ip => exact after.1.onTime _ _
  | Ethernet =>
    dsimp only at before after
    split at before <;> rename_i size
    · rw [ite_eq_left size] at after
      exact before.1.onTime_settings after.1 (Nat.le_max_right _ _) settings starts
    · rw [ite_eq_right size] at after
      exact after.1.onTime _ _

/-- On Ethernet the last event of Link's log is at Link's clock. -/
theorem configuredLinkRel_latest {cfg : _root_.Link.Calls.Config} {mtu : U32} {s : lm.State}
    {l : List LinkConfigEv} {h : List PollLinkEv} (rel : configuredLinkRelForMedium cfg mtu .Ethernet s l h) :
    (linkConfigRfc cfg).latest l = s.now.val := by
  unfold configuredLinkRelForMedium at rel
  dsimp only at rel
  split at rel <;> obtain ⟨⟨_, body⟩, _⟩ := rel
  · exact linkConfigRuns_latest body.runs body.inv
  · exact (linkConfigRuns_clock_eq_latest body.runs).symm.trans body.inv.shadow.clock_eq

/-- On Ethernet a call is at the stack's clock: no event of Link's log is later. -/
theorem PublicBase.ethernet_clock {p : PublicProfile} (base : PublicBase p) {link : p.link.State}
    {target now : U64} {l : List LinkConfigEv} {h : List PollLinkEv} (on : base.medium = .Ethernet)
    (stage : base.linkClock.Stage link target l h) (early : target.val ≤ now.val) (cap : now.val < U64.max) :
    base.link.r₁.clock l now = now.val := by
  have rel := base.linkClock.at_target stage
  have clock := base.linkClock.atTarget_clock stage
  generalize base.linkClock.atTarget link target = there at rel clock
  rw [base.linkRel, on] at rel
  rw [base.linkRfc, Machines.Rfc.clock, configuredLinkRel_latest rel, clock, Machines.callTime]
  omega

#print axioms PublicBase.settings_stamped
#print axioms PublicBase.ethernet_clock

end StackGlue.Poll
