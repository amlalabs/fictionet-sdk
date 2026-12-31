import DhcpEngine.Effect.Server.Upkeep.UnmarkRow
import FictionetEngineDhcp

/-! # `upkeep::State::unmark_probation_over`, the one place proofs read it

`unmark_probation_over s now_s probation`: marks every declined address whose probation is over at
`now_s`.

Form: fold loop over the rows of `declined` (`UnmarkRow`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- One row of `unmark_probation_over`. -/
abbrev UnmarkProbationOverStep (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (now_s : U64) (probation : Option U64) :=
  UnmarkRow inst config (fun s => inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref
    s.declined)
    (·.address) (fun d => server.table.probation_over d now_s probation) .Undeclined

/-- The effect lemma of `upkeep::State::unmark_probation_over`. -/
theorem unmark_probation_over_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (now_s : U64) (probation : Option U64) (r : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.upkeep.State.unmark_probation_over inst s config now_s probation = ok r ↔
      Loop.LoopFold s.declined_len (UnmarkProbationOverStep inst config now_s probation) 0#usize s r
        := by
  have run := unmark_rows
    (fun s i => server.upkeep.State.unmark_probation_over_loop inst s config.pools config.values
      config.explicit config.clients config.classes config.subnets config.rules now_s probation i)
    (fun s => s.declined_len) _ (fun _ _ => rfl)
    (fun s i => by
      conv_lhs => rw [server.upkeep.State.unmark_probation_over_loop]
      simp only [DhcpAddress.to_bits_eq, bind_ok]
      rfl)
    0#usize s
  unfold server.upkeep.State.unmark_probation_over
  rw [Library.bind_eq_ok]
  constructor
  · rintro ⟨t, loop, h⟩
    obtain ⟨last, fold, rfl⟩ := (run t).1 loop
    cases Library.ok_inj h
    exact fold
  · exact fun fold => ⟨_, (run _).2 ⟨r, fold, rfl⟩, rfl⟩

end DhcpServerUpkeep
