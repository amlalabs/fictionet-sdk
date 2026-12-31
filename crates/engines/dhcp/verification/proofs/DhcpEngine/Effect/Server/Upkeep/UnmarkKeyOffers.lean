import DhcpEngine.Effect.Server.Upkeep.UnmarkRow
import FictionetEngineDhcp

/-! # `upkeep::State::unmark_key_offers`, the one place proofs read it

`unmark_key_offers s key`: marks every offer to the client `key`.

Form: fold loop over the rows of `offers` (`UnmarkRow`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- One row of `unmark_key_offers`. -/
abbrev UnmarkKeyOffersStep (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (key : server.Key) :=
  UnmarkRow inst config (fun s => inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.offers)
    (·.address) (fun o => server.table.same_key o.key key) .Unheld

/-- The effect lemma of `upkeep::State::unmark_key_offers`. -/
theorem unmark_key_offers_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (key : server.Key) (r : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.upkeep.State.unmark_key_offers inst s config key = ok r ↔
      Loop.LoopFold s.offers_len (UnmarkKeyOffersStep inst config key) 0#usize s r := by
  have run := unmark_rows
    (fun s i => server.upkeep.State.unmark_key_offers_loop inst s config.pools config.values
      config.explicit config.clients config.classes config.subnets config.rules key i)
    (fun s => s.offers_len) _ (fun _ _ => rfl)
    (fun s i => by
      conv_lhs => rw [server.upkeep.State.unmark_key_offers_loop]
      simp only [DhcpAddress.to_bits_eq, bind_ok]
      rfl)
    0#usize s
  unfold server.upkeep.State.unmark_key_offers
  rw [Library.bind_eq_ok]
  constructor
  · rintro ⟨t, loop, h⟩
    obtain ⟨last, fold, rfl⟩ := (run t).1 loop
    cases Library.ok_inj h
    exact fold
  · exact fun fold => ⟨_, (run _).2 ⟨r, fold, rfl⟩, rfl⟩

end DhcpServerUpkeep
