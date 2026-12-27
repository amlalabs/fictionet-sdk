import FictionetLayerTcp

/-! # The reopen state a row is cleared to

`Conn::close_row`, `Conn::listen_again` and `Conn::open_active` clear the
row's reopen state field by field (`from_tw` is false and `prev_max` is `CYCLE`); the translation writes that
value as a structure literal. It is `ReopenState::NONE`.
-/

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

theorem reopenState_NONE_lit :
    ({ from_tw := false, prev_max := seq.CYCLE } : conn.ReopenState) =
      conn.ReopenState.NONE := by
  unfold conn.ReopenState.NONE; rfl

/-- The parts of the empty reopen state. -/
theorem conn.ReopenState.NONE_eq :
    conn.ReopenState.NONE = { from_tw := false, prev_max := seq.CYCLE } :=
  reopenState_NONE_lit.symm

end fictionet_layer_tcp
