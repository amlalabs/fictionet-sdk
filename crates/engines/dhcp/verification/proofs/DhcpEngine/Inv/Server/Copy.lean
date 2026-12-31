import DhcpEngine.Inv.Server.Frame

/-! # A copy of the state keeps the invariant

The invariant reads the tables through `viewOf` alone. So it holds of a state whose tables are others with the same rows. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerInvFrame

set_option autoImplicit false

namespace DhcpServerInv

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type} {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
  {config : server.config.Config} {s : server.State M B O D Pl J Po Va Pa Cl Cs Su}

theorem Inv.of_views (inv : Inv inst config s) {bindings : B} {offers : O} {declined : D} {places : Pl} {joined : J}
    (sameBindings : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst bindings =
      viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings)
    (sameOffers : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst offers =
      viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers)
    (sameDeclined : viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst declined =
      viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined)
    (samePlaces : viewOf inst.coreconvertAsRefSelf_PlacesSlicePlaceInst places =
      viewOf inst.coreconvertAsRefSelf_PlacesSlicePlaceInst s.places)
    (sameJoined : viewOf inst.coreconvertAsRefSelf_JoinedSliceU8Inst joined =
      viewOf inst.coreconvertAsRefSelf_JoinedSliceU8Inst s.joined) :
    Inv inst config { s with bindings, offers, declined, places, joined } := by
  refine (inv_iff inst config _).2 fun field => ?_
  have holds := (inv_iff inst config s).1 inv field
  cases field
  case placesGeom => exact ⟨holds.sum, by simpa only [placesOf, samePlaces] using holds.len, by simpa only [placesOf, samePlaces] using holds.links⟩
  case placesCounts =>
    exact ⟨by simpa only [placesOf, rowsOf, samePlaces, sameBindings] using holds.recorded,
      by simpa only [placesOf, rowsOf, nowOf, samePlaces, sameBindings] using holds.live⟩
  all_goals
    simpa only [Fld.holds, rowsOf, offersOf, declinedOf, nowOf, sameBindings, sameOffers, sameDeclined, sameJoined] using holds

end DhcpServerInv
