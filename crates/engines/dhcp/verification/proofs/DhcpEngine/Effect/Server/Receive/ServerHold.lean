import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::State::hold`, the one place proofs read it

`Server::hold offer`: unmarks replaced offers in the places arena
(`unmark_replaced`), then holds `offer` in the server's offers arena
(`table::hold` on the arena the memory lends mutably). When the table holds
it, the server keeps the new rows and their count, and marks `offer.address`
as `Held` in the places arena when `now_ms < offer.held_until_ms`; when it
does not, the server keeps the rows the table answered, with the count as it
was.

Form: branching (three outcomes: `refused`, `held_marked`, `held_unmarked`).
`HoldRun` has one constructor per outcome and `hold_effect` is the iff;
`withOffers` and `withHeld` are the server with an offers arena put back. It
is the only proof that unfolds `receive::State::hold`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerRecv

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The server with offers arena `t`. -/
def withOffers (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (t : O) : server.State M B O D Pl J
    Po Va Pa Cl Cs Su :=
  { s with offers := t }

/-- The server with offers arena `t` holding `n` offers. -/
def withHeld (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (t : O) (n : Usize) : server.State M
    B O D Pl J Po Va Pa Cl Cs Su :=
  { s with offers_len := n, offers := t }

/-- A run of `Server::hold`, one constructor per outcome. -/
inductive HoldRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (offer : server.Offer) : Bool × server.State M B O D Pl J Po Va Pa Cl Cs Su → Prop
  /-- The table does not hold the offer: its rows put back, the count kept. -/
  | refused {s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      {so : Slice server.Offer} {back : Slice server.Offer → O}
      {rows : Slice server.Offer}
      (unmark : server.upkeep.State.unmark_replaced inst s config offer = ok s1)
      (lend : inst.coreconvertAsMutSelf_OffersSliceOfferInst.as_mut s1.offers =
        ok (so, back))
      (table : server.table.hold so s1.offers_len offer = ok (none, rows)) :
      HoldRun inst s config offer (false, withOffers s1 (back rows))
  /-- The table holds the offer and its hold is in the future: marked `Held`. -/
  | held_marked {s1 s2 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      {so : Slice server.Offer} {back : Slice server.Offer → O}
      {rows : Slice server.Offer} {n : Usize}
      (unmark : server.upkeep.State.unmark_replaced inst s config offer = ok s1)
      (lend : inst.coreconvertAsMutSelf_OffersSliceOfferInst.as_mut s1.offers =
        ok (so, back))
      (table : server.table.hold so s1.offers_len offer = ok (some n, rows))
      (future : s1.now_ms < offer.held_until_ms)
      (marked : server.upkeep.State.mark inst (withHeld s1 (back rows) n) config
        (num offer.address) .Held = ok s2) :
      HoldRun inst s config offer (true, s2)
  /-- The table holds the offer and its hold is not in the future: not marked. -/
  | held_unmarked {s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      {so : Slice server.Offer} {back : Slice server.Offer → O}
      {rows : Slice server.Offer} {n : Usize}
      (unmark : server.upkeep.State.unmark_replaced inst s config offer = ok s1)
      (lend : inst.coreconvertAsMutSelf_OffersSliceOfferInst.as_mut s1.offers =
        ok (so, back))
      (table : server.table.hold so s1.offers_len offer = ok (some n, rows))
      (past : ¬ s1.now_ms < offer.held_until_ms) :
      HoldRun inst s config offer (true, withHeld s1 (back rows) n)

/-- The effect lemma of `receive::State::hold`. -/
theorem hold_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (offer : server.Offer) (r : Bool × server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.receive.State.hold inst s config offer = ok r ↔ HoldRun inst s config offer r := by
  unfold server.receive.State.hold
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨s1, hu, h⟩ := bind_ok_iff.1 h
    obtain ⟨so, back, hm, h⟩ := bind_pair_ok_iff.1 h
    obtain ⟨o, rows, ht, h⟩ := bind_pair_ok_iff.1 h
    cases o with
    | none =>
      cases ok_inj h
      exact .refused hu hm ht
    | some n =>
      by_cases hlt : s1.now_ms < offer.held_until_ms
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨s2, hmk, h⟩ := bind_ok_iff.1 h
        cases ok_inj h
        exact .held_marked hu hm ht hlt hmk
      · simp only [hlt, ↓reduceIte] at h
        cases ok_inj h
        exact .held_unmarked hu hm ht hlt
  · intro hr
    cases hr with
    | refused hu hm ht =>
      rw [hu, bind_ok, bind_pair _ _ _ _ hm, bind_pair _ _ _ _ ht]
      rfl
    | held_marked hu hm ht hlt hmk =>
      rw [hu, bind_ok, bind_pair _ _ _ _ hm, bind_pair _ _ _ _ ht]
      simp only [hlt, ↓reduceIte]
      unfold withHeld at hmk
      rw [hmk, bind_ok]
    | held_unmarked hu hm ht hlt =>
      rw [hu, bind_ok, bind_pair _ _ _ _ hm, bind_pair _ _ _ _ ht]
      simp only [hlt, ↓reduceIte]
      rfl

end DhcpServerRecv
