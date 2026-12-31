import RestsOnFoundations
import LayerLinkAcceptance.InUseShipped
import LayerLinkAcceptance.Refused
import LinkLayer.Top.MeetsRfc
import RfcFormLinkClassWitnesses

/-! The release theorems of the library `layerLink`, the wrong links the one on the running stack refuses, and the order in which
Link tells IP its parameters: a host that tells newer ones first is refused, and one with a full queue may leave out those replaced.
Each rests on Lean's foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  LinkLayerTop.owned_link_meets_rfc

#rests_on_foundations
  LinkInUse.meets_shipped
  LinkInUse.spoofing_refused
  LinkInUse.unlimited_refused
  LinkInUse.fixed_refused

#rests_on_foundations
  Link.Calls.ClassWitnesses.newer_parameters_first_refuted
  Link.Calls.ClassWitnesses.full_queue_tells_newest
