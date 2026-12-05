import DhcpEngine.Effect.Server.Sound
import DhcpEngine.Effect.Server.Table.DropDeclined
import DhcpEngine.Effect.Server.Table.DropOffers
import DhcpEngine.Effect.Server.Table.DropKeyOffers
import DhcpEngine.Effect.Server.Sound
import DhcpEngine.Effect.Server.Table.SameKey
import DhcpEngine.Lemmas.Server.TableR
import DhcpEngine.Lemmas.Server.TableD
import DhcpEngine.Lemmas.Server.OutLen

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerPoolsD DhcpServerTableD
  DhcpServerTotalGrant

namespace DhcpServerTotalRequest

variable {M B O D J : Type} (inst : server.Memory M B O D J)

/-- `forget_offer` returns on a state whose held offers fit their arena and
hold keys of at most 255 octets. -/
theorem forget_offer_total (laws : Laws inst) (s : server.Server M B O D J)
    (holen : s.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).length)
    (hkeys : ∀ o ∈ offersOf inst s, o.key.length.val ≤ 255) (key : server.Key)
    (hk : key.length.val ≤ 255) :
    ∃ s', server.acknowledge.Server.forget_offer inst s key = ok s' := by
  unfold server.acknowledge.Server.forget_offer
  obtain ⟨so, back, href, ⟨hmut, -⟩⟩ := laws.offers s.arenas.offers
  rw [hmut, DhcpServerDraft.bind_ok₂]
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers = so.val := by
    simp [viewOf, href]
  obtain ⟨⟨kept, rows'⟩, h⟩ := DhcpServerDrop.drop_key_offers_total so s.offers_len key
    (by rw [← hview]; exact holen) (DhcpServerTableR.keepOffer key) DhcpServerTableR.keepOffer_of
    (by intro o ho; apply hkeys; simpa [offersOf, hview] using ho) hk
  simp only [h, DhcpServerDraft.bind_ok₂]
  exact ⟨_, rfl⟩


end DhcpServerTotalRequest
