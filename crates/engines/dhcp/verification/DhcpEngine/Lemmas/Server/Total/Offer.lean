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

variable {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)

/-- `forget_offer` returns on a state whose held offers fit their arena,
hold keys of at most 255 octets, and maintain the places invariants. -/
theorem forget_offer_total (laws : Laws inst) (s : server.Server M B O D Pl J)
    (holen : s.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).length)
    (hkeys : ∀ o ∈ offersOf inst s, o.key.length.val ≤ 255)
    (hpg : PlacesGeom inst s) (hpc : PlacesCounts inst s)
    (key : server.Key) (hk : key.length.val ≤ 255) :
    ∃ s', server.acknowledge.Server.forget_offer inst s key = ok s' := by
  obtain ⟨p', hu, -, -⟩ := DhcpServerPlacesInv.unmark_key_offers_inv inst laws s key holen hkeys hk
    hpg hpc
  obtain ⟨so, back, href, ⟨hmut, -⟩⟩ := laws.offers s.arenas.offers
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers = so.val := by
    simp [viewOf, href]
  obtain ⟨⟨kept, rows'⟩, h⟩ := DhcpServerDrop.drop_key_offers_total so s.offers_len key
    (by rw [← hview]; exact holen) (DhcpServerTableR.keepOffer key) DhcpServerTableR.keepOffer_of
    (by intro o ho; apply hkeys; simpa [offersOf, hview] using ho) hk
  exact ⟨_, DhcpServerAck.forget_offer_eq inst s
    { s with arenas := { s.arenas with places := p' } } key so back kept rows' hu hmut h⟩

end DhcpServerTotalRequest
