import DhcpEngine.Effect.Server.Lib

/-! # `notice::Server::offered_to`, the one place proofs read it

`offered_to request interface address`: `false` when the request's network
(`receive::net_of`) is on no pool (`config::pool_of`), its client identifier
is longer than a key keeps (`KEY_BYTES_MAX`), or no offer of `address` is on
record (`table::offer_of`); else whether the first offer of it is on the
client's pool row to the client's key (`table::same_key`, `Request::key`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerNotice

variable {M B O D J : Type}

/-- `offered_to` of a network on no pool. -/
theorem offered_to_none (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (iface a : U32) {x : U32}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of s.config.pools x = ok none) :
    server.notice.Server.offered_to inst s r iface a = ok false := by
  unfold server.notice.Server.offered_to
  rw [hx, bind_ok, ho, bind_ok]

/-- `offered_to` of a client identifier longer than a key keeps. -/
theorem offered_to_long (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (iface a : U32) {x : U32} {p : Usize}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of s.config.pools x = ok (some p))
    (hl : r.client_id.length > server.KEY_BYTES_MAX) :
    server.notice.Server.offered_to inst s r iface a = ok false := by
  unfold server.notice.Server.offered_to
  rw [hx, bind_ok, ho, bind_ok]
  simp only [hl, ↓reduceIte]

/-- `offered_to` of an address with no offer on record. -/
theorem offered_to_no_offer (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (iface a : U32) {x : U32} {p : Usize} {sj : Slice U8}
    {k : server.Key} {so : Slice server.Offer}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of s.config.pools x = ok (some p))
    (hl : ¬ r.client_id.length > server.KEY_BYTES_MAX)
    (hj : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_JoinedSliceU8Inst
      s.arenas.joined = ok sj)
    (hk : server.request.Request.key r sj = ok k)
    (hs : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
      s.arenas.offers = ok so)
    (hf : server.table.offer_of so s.offers_len a = ok none) :
    server.notice.Server.offered_to inst s r iface a = ok false := by
  unfold server.notice.Server.offered_to
  rw [hx, bind_ok, ho, bind_ok]
  simp only [hl, ↓reduceIte, hj, bind_ok, hk, hs, hf]

/-- `offered_to` of an address whose first offer on record is row `i`:
whether that offer is on pool row `p` to key `k`. -/
theorem offered_to_offer (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (iface a : U32) {x : U32} {p i : Usize} {sj : Slice U8}
    {k : server.Key} {so : Slice server.Offer} {o : server.Offer} {b : Bool}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of s.config.pools x = ok (some p))
    (hl : ¬ r.client_id.length > server.KEY_BYTES_MAX)
    (hj : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_JoinedSliceU8Inst
      s.arenas.joined = ok sj)
    (hk : server.request.Request.key r sj = ok k)
    (hs : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
      s.arenas.offers = ok so)
    (hf : server.table.offer_of so s.offers_len a = ok (some i))
    (hi : Slice.index_usize so i = ok o) (hb : server.table.same_key o.key k = ok b) :
    server.notice.Server.offered_to inst s r iface a = ok (decide (o.pool = p) && b) := by
  unfold server.notice.Server.offered_to
  rw [hx, bind_ok, ho, bind_ok]
  simp only [hl, ↓reduceIte, hj, bind_ok, hk, hs, hf, hi, hb]

end DhcpServerNotice
