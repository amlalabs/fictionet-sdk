import FictionetEngineDhcp

/-! # `receive::Server::tables`, the one place proofs read it

`tables`: the rows in use of the bindings, offers and declined arenas, and
the server's clock in milliseconds.

Form: straight-line (one outcome). `tables_eq` is its equation lemma, with
the arenas' views and their prefixes. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

variable {M B O D Pl J : Type}

/-- The effect lemma of `receive::Server::tables`. -/
theorem tables_eq (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    {sb b1 : Slice server.Binding} {so o1 : Slice server.Offer} {sd d1 : Slice server.Declined}
    (hb : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.arenas.bindings = ok sb)
    (hb1 : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice server.Binding) sb
      { «end» := s.bindings_len } = ok b1)
    (ho : inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.arenas.offers = ok so)
    (ho1 : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice server.Offer) so
      { «end» := s.offers_len } = ok o1)
    (hd : inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref s.arenas.declined = ok sd)
    (hd1 : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice server.Declined) sd
      { «end» := s.declined_len } = ok d1) :
    server.receive.Server.tables inst s =
      ok { bindings := b1, offers := o1, declined := d1, now_ms := s.now_ms } := by
  unfold server.receive.Server.tables
  simp only [hb, hb1, ho, ho1, hd, hd1, bind_ok]

end DhcpServerRecv
