import LinkLayer.Lemmas.Arp.Clock

/-! # Only `Link::set_hardware_addr` changes the station's address, and no call turns the clock back -/

open Aeneas Aeneas.Std fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

/-- The link keeps its station address, and its clock is not turned back. -/
abbrev StationLater (before after : ArrayLink) : Prop :=
  after.address = before.address ∧ before.now.val ≤ after.now.val

theorem StationLater.refl (link : ArrayLink) : StationLater link link := ⟨rfl, Nat.le_refl _⟩

theorem StationLater.trans {a b c : ArrayLink} (first : StationLater a b) (next : StationLater b c) :
    StationLater a c := ⟨next.1.trans first.1, first.2.trans next.2⟩

/-- Every step keeps both. -/
theorem stationKeeper (start : ArrayLink) : Keeper (StationLater start) :=
  (heldKeeper (R := (·.address = start.address)) fun same old => (congrArg (·.1.2.2.2) same).trans old).both
    (clockKeeper (R := (start.now.val ≤ ·.val)) fun on old => old.trans on.not_back)

end LinkLayerTop
