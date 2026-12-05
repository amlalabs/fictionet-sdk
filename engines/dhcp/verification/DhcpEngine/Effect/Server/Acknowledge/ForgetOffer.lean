import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `acknowledge::Server::forget_offer`, the one place proofs read it

`forget_offer key`: the held offers of `key` go (`drop_key_offers` on the
offers arena); nothing else changes. `forget_offer_eq` builds a run,
`forget_offer_run` reads one.

Form: straight-line (one outcome). `forget_offer_eq` is its equation lemma
with `drop_key_offers`'s answer; `forget_offer_run` reads a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D J : Type}

/-- `forget_offer`, through the answer of `drop_key_offers`. -/
theorem forget_offer_eq (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (key : server.Key) (so : Slice server.Offer) (back : Slice server.Offer → O)
    (kept : Usize) (so' : Slice server.Offer)
    (hmut : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_OffersSliceOfferInst
      s.arenas.offers = ok (so, back))
    (hd : server.table.drop_key_offers so s.offers_len key = ok (kept, so')) :
    server.acknowledge.Server.forget_offer inst s key =
      ok { s with offers_len := kept, arenas := { s.arenas with offers := back so' } } := by
  unfold server.acknowledge.Server.forget_offer
  rw [hmut, DhcpServerDraft.bind_ok₂, hd, DhcpServerDraft.bind_ok₂]

/-- A run of `forget_offer`: `drop_key_offers` answered, and the offers are
its rows. -/
theorem forget_offer_run (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (key : server.Key) (so : Slice server.Offer) (back : Slice server.Offer → O)
    (s1 : server.Server M B O D J)
    (hmut : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_OffersSliceOfferInst
      s.arenas.offers = ok (so, back))
    (h : server.acknowledge.Server.forget_offer inst s key = ok s1) :
    ∃ kept so', server.table.drop_key_offers so s.offers_len key = ok (kept, so') ∧
      s1 = { s with offers_len := kept, arenas := { s.arenas with offers := back so' } } := by
  unfold server.acknowledge.Server.forget_offer at h
  rw [hmut, bind_ok] at h
  simp only at h
  obtain ⟨⟨kept, so'⟩, hd, h⟩ := bind_ok_iff.1 h
  exact ⟨kept, so', hd, (ok_inj h).symm⟩

end DhcpServerAck
