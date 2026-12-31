import DhcpEngine.Effect.Server.Upkeep.UnmarkRow
import FictionetEngineDhcp

/-! # `upkeep::State::unmark_ended_offers`, the one place proofs read it

`unmark_ended_offers s now_ms`: marks every offer whose hold is over at `now_ms`.

Form: fold loop over the rows of `offers` (`UnmarkRow`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- Whether the hold of an offer is over at `now_ms`. -/
def holdOver (now_ms : U64) (o : server.Offer) : Result Bool :=
  ok (decide (now_ms ≥ o.held_until_ms))

/-- One row of `unmark_ended_offers`. -/
abbrev UnmarkEndedOffersStep (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (now_ms : U64) :=
  UnmarkRow inst config (fun s => inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.offers)
    (·.address) (holdOver now_ms) .Unheld

/-- The effect lemma of `upkeep::State::unmark_ended_offers`. -/
theorem unmark_ended_offers_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (now_ms : U64) (r : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.upkeep.State.unmark_ended_offers inst s config now_ms = ok r ↔
      Loop.LoopFold s.offers_len (UnmarkEndedOffersStep inst config now_ms) 0#usize s r := by
  have run := unmark_rows (ends := holdOver now_ms)
    (fun s i => server.upkeep.State.unmark_ended_offers_loop inst s config.pools config.values
      config.explicit config.clients config.classes config.subnets config.rules now_ms i)
    (fun s => s.offers_len) _ (fun _ _ => rfl)
    (fun s i => by
      conv_lhs => rw [server.upkeep.State.unmark_ended_offers_loop]
      simp only [holdOver, DhcpAddress.to_bits_eq, bind_ok, decide_eq_true_eq]
      rfl)
    0#usize s
  unfold server.upkeep.State.unmark_ended_offers
  rw [Library.bind_eq_ok]
  constructor
  · rintro ⟨t, loop, h⟩
    obtain ⟨last, fold, rfl⟩ := (run t).1 loop
    cases Library.ok_inj h
    exact fold
  · exact fun fold => ⟨_, (run _).2 ⟨r, fold, rfl⟩, rfl⟩

end DhcpServerUpkeep
