import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Lemmas.Server.Places.Inv
import DhcpEngine.Effect.Server.Table.DropDeclined
import DhcpEngine.Effect.Server.Table.DropOffers
import DhcpEngine.Effect.Server.Table.DropKeyOffers
import DhcpEngine.Effect.Server.Table.SameKey
import DhcpEngine.Lemmas.Server.TableR
import DhcpEngine.Lemmas.Server.TableD
import DhcpEngine.Lemmas.Server.OutLen
import DhcpEngine.Effect.Server.Acknowledge.ForgetOffer

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerPoolsD DhcpServerTableD
  DhcpServerTotalGrant

namespace DhcpServerTotalRequest

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)

/-- `forget_offer` returns on a state whose held offers fit their arena,
hold keys of at most 255 octets, and maintain the places invariants. -/
theorem forget_offer_total (laws : Laws inst) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config)
    (holen : s.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers).length)
    (hkeys : ∀ o ∈ offersOf inst s, o.key.length.val ≤ 255)
    (hpg : PlacesGeom inst s config) (hpc : PlacesCounts inst s config)
    (key : server.Key) (hk : key.length.val ≤ 255) :
    ∃ s', server.acknowledge.State.forget_offer inst s config key = ok s' := by
  obtain ⟨p', hu, -, -⟩ := DhcpServerPlacesInv.unmark_key_offers_inv inst laws s config key holen
      hkeys hk
    hpg hpc
  obtain ⟨so, back, href, ⟨hmut, -⟩⟩ := laws.offers s.offers
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers = so.val := by
    simp [viewOf, href]
  obtain ⟨⟨kept, rows'⟩, h⟩ := DhcpServerDrop.drop_key_offers_total so s.offers_len key
    (by rw [← hview]; exact holen) (DhcpServerTableR.keepOffer key) DhcpServerTableR.keepOffer_of
    (by intro o ho; apply hkeys; simpa [offersOf, hview] using ho) hk
  exact ⟨_, DhcpServerAck.forget_offer_eq inst s
    { s with places := p' } config key so back kept rows' hu hmut h⟩

end DhcpServerTotalRequest
