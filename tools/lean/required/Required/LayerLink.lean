import RestsOnFoundations
import LayerLinkAcceptance.InUseShipped
import LayerLinkAcceptance.Refused
import LinkLayer.Top.MeetsRfc

/-! The release theorems of the library `layerLink`, and the wrong links the one on the running stack refuses.
Each rests on Lean's foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  LinkLayerTop.owned_link_meets_rfc

#rests_on_foundations
  LinkInUse.meets_shipped
  LinkInUse.spoofing_refused
  LinkInUse.unlimited_refused
  LinkInUse.fixed_refused
