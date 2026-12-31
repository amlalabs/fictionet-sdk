import DhcpEngine.Lemmas.Server.Lib

/-! # `table::stored_sound`, the one place proofs read it

`stored_sound several params`: `params_sound` and then `params_vendor` pass.

Form: a check answering a `Bool`. `stored_sound_true` is the iff for `true`;
every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `table::stored_sound`. -/
theorem stored_sound_true (several : Bool) (p : server.Params) :
    server.table.stored_sound several p = ok true ↔
      server.table.params_sound p = ok true ∧ server.table.params_vendor several p = ok true := by
  unfold server.table.stored_sound
  exact guard_true

end DhcpServerEffect
