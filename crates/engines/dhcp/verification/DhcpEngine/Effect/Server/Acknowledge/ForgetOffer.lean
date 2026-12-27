import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `acknowledge::Server::forget_offer`, the one place proofs read it

`forget_offer key`: unmarks `key`'s held offers in the places arena
(`unmark_key_offers`) and drops them (`drop_key_offers` on the offers arena);
nothing else changes.

Form: straight-line (one outcome). `forget_offer_effect` states a run as
`ForgetOfferRun`; `forget_offer_eq` builds one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J : Type}

/-- A run of `acknowledge::Server::forget_offer`. -/
inductive ForgetOfferRun (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (key : server.Key) : server.Server M B O D Pl J → Prop
  | mk {s1 : server.Server M B O D Pl J} {so : Slice server.Offer} {back : Slice server.Offer → O}
      {kept : Usize} {so' : Slice server.Offer}
      (unmarked : server.upkeep.Server.unmark_key_offers inst s key = ok s1)
      (view : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_OffersSliceOfferInst
        s1.arenas.offers = ok (so, back))
      (dropped : server.table.drop_key_offers so s1.offers_len key = ok (kept, so')) :
      ForgetOfferRun inst s key
        { s1 with offers_len := kept, arenas := { s1.arenas with offers := back so' } }

/-- The effect lemma of `acknowledge::Server::forget_offer`. -/
theorem forget_offer_effect (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (key : server.Key) (s' : server.Server M B O D Pl J) :
    server.acknowledge.Server.forget_offer inst s key = ok s' ↔
      ForgetOfferRun inst s key s' := by
  unfold server.acknowledge.Server.forget_offer
  constructor
  · intro h
    obtain ⟨s1, hu, h⟩ := bind_ok_iff.1 h
    obtain ⟨⟨so, back⟩, hm, h⟩ := bind_ok_iff.1 h
    dsimp only at h
    obtain ⟨⟨kept, so'⟩, hd, h⟩ := bind_ok_iff.1 h
    cases ok_inj h
    exact .mk hu hm hd
  · rintro ⟨hu, hm, hd⟩
    rw [hu, bind_ok, hm, DhcpServerDraft.bind_ok₂, hd, DhcpServerDraft.bind_ok₂]

/-- Building a run of `forget_offer` from `unmark_key_offers` and `drop_key_offers`. -/
theorem forget_offer_eq (inst : server.Memory M B O D Pl J) (s s1 : server.Server M B O D Pl J)
    (key : server.Key) (so : Slice server.Offer) (back : Slice server.Offer → O)
    (kept : Usize) (so' : Slice server.Offer)
    (hu : server.upkeep.Server.unmark_key_offers inst s key = ok s1)
    (hmut : core.convert.AsMut.as_mut inst.coreconvertAsMutSelf_OffersSliceOfferInst
      s1.arenas.offers = ok (so, back))
    (hd : server.table.drop_key_offers so s1.offers_len key = ok (kept, so')) :
    server.acknowledge.Server.forget_offer inst s key =
      ok { s1 with offers_len := kept, arenas := { s1.arenas with offers := back so' } } :=
  (forget_offer_effect inst s key _).2 (.mk hu hmut hd)

end DhcpServerAck
