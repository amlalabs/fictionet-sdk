import DhcpEngine.Effect.Server.Lib

/-! # `acknowledge::Server::answered`, the one place proofs read it

`answered pool key kind xid`: for a DHCPREQUEST in SELECTING state, the
offer row of the client (`offer_row`) for the requested address and the
request's 'xid'; none for the other forms. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D J : Type}

/-- `answered` of a request not in SELECTING state: none. -/
theorem answered_other (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (pool : Usize) (key : server.Key) (kind : server.receive.RequestKind) (xid : U32)
    (h : ∀ q a, kind ≠ .Selecting q a) :
    server.acknowledge.Server.answered inst s pool key kind xid = ok none := by
  unfold server.acknowledge.Server.answered
  cases kind with
  | Selecting q a => exact absurd rfl (h q a)
  | _ => rfl

/-- `answered` in SELECTING state when `offer_row` finds no row: none. -/
theorem answered_none (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (pool : Usize) (key : server.Key) (q a xid : U32) (rows : Slice server.Offer)
    (href : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
      s.arenas.offers = ok rows)
    (hr : server.table.offer_row rows s.offers_len pool key a xid = ok none) :
    server.acknowledge.Server.answered inst s pool key (.Selecting q a) xid = ok none := by
  unfold server.acknowledge.Server.answered
  simp only [href, bind_ok, hr]

/-- `answered` in SELECTING state when `offer_row` finds row `j`: that offer. -/
theorem answered_some (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (pool : Usize) (key : server.Key) (q a xid : U32) (rows : Slice server.Offer) (j : Usize)
    (href : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
      s.arenas.offers = ok rows)
    (hr : server.table.offer_row rows s.offers_len pool key a xid = ok (some j))
    (hj : j.val < rows.val.length) :
    server.acknowledge.Server.answered inst s pool key (.Selecting q a) xid =
      ok (some rows.val[j.val]) := by
  unfold server.acknowledge.Server.answered
  simp only [href, bind_ok, hr, index_ok rows j hj]

end DhcpServerAck
