import FictionetLayerTcp.Groups.conn_Idle_Insts_CoreCmpPartialEqIdle_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.Idle.eq_eq (left right : conn.Idle) :
    conn.Idle.Insts.CoreCmpPartialEqIdle.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.Idle.Insts.CoreCmpPartialEqIdle.eq
  rfl

end fictionet_layer_tcp
