import FictionetLayerTcp.Groups.conn_State_Insts_CoreCmpPartialEqState_eq

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Two TCP states compare equal when their discriminants agree. -/
theorem conn.State.eq_eq (left right : conn.State) :
    conn.State.Insts.CoreCmpPartialEqState.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.State.Insts.CoreCmpPartialEqState.eq
  rfl

end fictionet_layer_tcp
