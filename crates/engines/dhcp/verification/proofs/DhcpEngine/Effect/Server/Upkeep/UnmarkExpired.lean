import DhcpEngine.Effect.Server.Upkeep.UnmarkRow
import FictionetEngineDhcp

/-! # `upkeep::State::unmark_expired`, the one place proofs read it

`unmark_expired s before_s now_s`: marks every binding active at `before_s` and not at `now_s`.

Form: fold loop over the rows of `bindings` (`UnmarkRow`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- Whether a binding active at `before_s` is not at `now_s`. -/
def expires (before_s now_s : U64) (b : server.Binding) : Result Bool := do
  let was ← server.table.active b before_s
  let still ← server.table.active b now_s
  ok (was && ¬ still)

/-- One row of `unmark_expired`. -/
abbrev UnmarkExpiredStep (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (before_s now_s : U64) :=
  UnmarkRow inst config (fun s => inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref
    s.bindings)
    (·.address) (expires before_s now_s) .Unlive

/-- The effect lemma of `upkeep::State::unmark_expired`. -/
theorem unmark_expired_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (before_s now_s : U64) (r : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.upkeep.State.unmark_expired inst s config before_s now_s = ok r ↔
      Loop.LoopFold s.bindings_len (UnmarkExpiredStep inst config before_s now_s) 0#usize s r := by
  have run := unmark_rows (ends := expires before_s now_s)
    (fun s i => server.upkeep.State.unmark_expired_loop inst s config.pools config.values
      config.explicit config.clients config.classes config.subnets config.rules before_s now_s i)
    (fun s => s.bindings_len) _ (fun _ _ => rfl)
    (fun s i => by
      conv_lhs => rw [server.upkeep.State.unmark_expired_loop]
      simp only [expires, DhcpAddress.to_bits_eq, bind_ok, Std.bind_assoc]
      rfl)
    0#usize s
  unfold server.upkeep.State.unmark_expired
  rw [Library.bind_eq_ok]
  constructor
  · rintro ⟨t, loop, h⟩
    obtain ⟨last, fold, rfl⟩ := (run t).1 loop
    cases Library.ok_inj h
    exact fold
  · exact fun fold => ⟨_, (run _).2 ⟨r, fold, rfl⟩, rfl⟩

end DhcpServerUpkeep
