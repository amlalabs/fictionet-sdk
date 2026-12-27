import RfcFormLinkCalls

/-! # A deferral is no own event of the link

The first half of `Rfc.Worth` for the link's RFC spec: a deferral
(`Ev.deferred`) takes the layer below's "later", so it is an input from
below and never an event of the link alone. -/

set_option autoImplicit false

open Machines

namespace Link
namespace Calls

/-- Every deferral takes something from below, so none is the link's own. -/
theorem rfc_defers_not_own (c : Config) : ∀ d, (rfc c).Defers d → ¬ (rfc c).Own d := by
  intro d hd hown
  obtain ⟨t, rfl⟩ : ∃ t, d = .deferred t := hd
  have h : (rfc c).below (.deferred t) = [] := hown.1
  exact absurd h (by simp [rfc, Rfc.ofSteps])

end Calls
end Link
