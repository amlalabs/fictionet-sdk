import DhcpEngine.Effect.Server.Upkeep.UnmarkRow
import FictionetEngineDhcp

/-! # `upkeep::State::unmark_replaced`, the one place proofs read it

`unmark_replaced s offer`: marks every offer that `offer` replaces.

Form: fold loop over the rows of `offers` (`UnmarkRow`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- One row of `unmark_replaced`. -/
abbrev UnmarkReplacedStep (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (offer : server.Offer) :=
  UnmarkRow inst config (fun s => inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.offers)
    (·.address) (fun o => server.table.replaced o offer.pool offer.key (num offer.address)) .Unheld

/-- The effect lemma of `upkeep::State::unmark_replaced`. -/
theorem unmark_replaced_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (offer : server.Offer) (r : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.upkeep.State.unmark_replaced inst s config offer = ok r ↔
      Loop.LoopFold s.offers_len (UnmarkReplacedStep inst config offer) 0#usize s r := by
  have run := unmark_rows
    (fun s i => server.upkeep.State.unmark_replaced_loop inst s config.pools config.values
      config.explicit config.clients config.classes config.subnets config.rules offer i)
    (fun s => s.offers_len) _ (fun _ _ => rfl)
    (fun s i => by
      conv_lhs => rw [server.upkeep.State.unmark_replaced_loop]
      simp only [DhcpAddress.to_bits_eq, bind_ok]
      rfl)
    0#usize s
  unfold server.upkeep.State.unmark_replaced
  rw [Library.bind_eq_ok]
  constructor
  · rintro ⟨t, loop, h⟩
    obtain ⟨last, fold, rfl⟩ := (run t).1 loop
    cases Library.ok_inj h
    exact fold
  · exact fun fold => ⟨_, (run _).2 ⟨r, fold, rfl⟩, rfl⟩

end DhcpServerUpkeep
