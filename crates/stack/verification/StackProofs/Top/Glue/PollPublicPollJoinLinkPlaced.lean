import LinkLayer.Top.Form.PlacesHeard
import StackProofs.Top.Glue.PollNetTraceModel

/-! # Places that Link gave away in a step -/

open LinkLayerForm (LinkConfigEv LinkPlacesForHeard LinkPlacesHeard)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m next : PublicModel p} {l es : List LinkConfigEv}

/-- Where Link carries IPv6, it gave a place away since `m` only for a neighbor heard of. -/
def LinkPlaced (m : PublicModel p) (l : List LinkConfigEv) : Prop :=
  m.base.medium = .Ethernet → 1280 ≤ m.base.mtu.val →
    ∃ es, l = m.linkLog ++ es ∧ LinkPlacesHeard m.base.linkCfg m.linkLog es

namespace LinkPlaced

/-- Events that keep every place. -/
theorem quiet (keep : ∀ e, .normal e ∈ es → LinkLayerState.KeepsPlaces e) (is : l = m.linkLog ++ es) : LinkPlaced m l :=
  fun _ _ => ⟨_, is, .quiet keep⟩

theorem same (is : l = m.linkLog) : LinkPlaced m l := .quiet (es := []) nofun (by simpa using is)

theorem settings {t : Nat} (at_ : ∀ e ∈ es, LinkLayerForm.SettingAt t e) (is : l = m.linkLog ++ es) : LinkPlaced m l :=
  fun _ _ => ⟨_, is, .settings at_⟩

theorem append (before : LinkPlaced m l)
    (next : 1280 ≤ m.base.mtu.val → LinkPlacesForHeard m.base.linkCfg l es) : LinkPlaced m (l ++ es) := fun eth six => by
  obtain ⟨earlier, rfl, placed⟩ := before eth six
  exact ⟨earlier ++ es, List.append_assoc .., placed.append (.of_receive (next six))⟩

theorem trans (first : LinkPlaced m next.linkLog) (base : next.base = m.base) (then_ : LinkPlaced next l) : LinkPlaced m l :=
  fun eth six => by
    unfold LinkPlaced at then_
    rw [base] at then_
    obtain ⟨before, is, placed⟩ := first eth six
    obtain ⟨after, rfl, more⟩ := then_ eth six
    rw [is] at more ⊢
    exact ⟨before ++ after, List.append_assoc .., placed.append more⟩

end LinkPlaced

end StackGlue.Poll
