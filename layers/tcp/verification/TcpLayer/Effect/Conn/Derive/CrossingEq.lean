import FictionetLayerTcp.Groups.conn_Crossing_Insts_CoreCmpPartialEqCrossing_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.Crossing.eq_eq (left right : conn.Crossing) :
    conn.Crossing.Insts.CoreCmpPartialEqCrossing.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.Crossing.Insts.CoreCmpPartialEqCrossing.eq
  rfl

end fictionet_layer_tcp
