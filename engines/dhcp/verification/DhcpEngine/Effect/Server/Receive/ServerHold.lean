import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::Server::hold`, the one place proofs read it

`Server::hold offer`: holds `offer` in the server's offers arena
(`table::hold` on the arena the memory lends mutably). When the table holds
it, the server keeps the new rows and their count; when it does not, the
server keeps the rows the table answered, with the count as it was.

Form: branching (two outcomes). `HoldRun` has one constructor per outcome
and `hold_effect` is the iff; `withOffers` and `withHeld` are the server
with an offers arena put back. It is the only proof that unfolds
`receive::Server::hold`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

variable {M B O D J : Type}

/-- The server with offers arena `t`. -/
def withOffers (s : server.Server M B O D J) (t : O) : server.Server M B O D J :=
  { s with arenas := { s.arenas with offers := t } }

/-- The server with offers arena `t` holding `n` offers. -/
def withHeld (s : server.Server M B O D J) (t : O) (n : Usize) : server.Server M B O D J :=
  { s with offers_len := n, arenas := { s.arenas with offers := t } }

/-- A run of `Server::hold`, one constructor per outcome. -/
inductive HoldRun (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (offer : server.Offer) : Bool × server.Server M B O D J → Prop
  /-- The table does not hold the offer: its rows put back, the count kept. -/
  | refused {so : Slice server.Offer} {back : Slice server.Offer → O}
      {rows : Slice server.Offer}
      (lend : inst.coreconvertAsMutSelf_OffersSliceOfferInst.as_mut s.arenas.offers =
        ok (so, back))
      (table : server.table.hold so s.offers_len offer = ok (none, rows)) :
      HoldRun inst s offer (false, withOffers s (back rows))
  /-- The table holds the offer: its rows put back with their count. -/
  | held {so : Slice server.Offer} {back : Slice server.Offer → O}
      {rows : Slice server.Offer} {n : Usize}
      (lend : inst.coreconvertAsMutSelf_OffersSliceOfferInst.as_mut s.arenas.offers =
        ok (so, back))
      (table : server.table.hold so s.offers_len offer = ok (some n, rows)) :
      HoldRun inst s offer (true, withHeld s (back rows) n)

/-- The effect lemma of `receive::Server::hold`. -/
theorem hold_effect (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (offer : server.Offer) (r : Bool × server.Server M B O D J) :
    server.receive.Server.hold inst s offer = ok r ↔ HoldRun inst s offer r := by
  unfold server.receive.Server.hold
  constructor
  · intro h
    obtain ⟨so, back, hm, h⟩ := bind_pair_ok_iff.1 h
    obtain ⟨o, rows, ht, h⟩ := bind_pair_ok_iff.1 h
    cases o with
    | none =>
      cases ok_inj h
      exact .refused hm ht
    | some n =>
      cases ok_inj h
      exact .held hm ht
  · intro hr
    cases hr with
    | refused hm ht =>
      rw [bind_pair _ _ _ _ hm, bind_pair _ _ _ _ ht]
      rfl
    | held hm ht =>
      rw [bind_pair _ _ _ _ hm, bind_pair _ _ _ _ ht]
      rfl

end DhcpServerRecv
