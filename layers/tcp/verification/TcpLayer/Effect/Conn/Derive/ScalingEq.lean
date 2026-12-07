import FictionetLayerTcp.Groups.conn_Scaling_Insts_CoreCmpPartialEqScaling_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.Scaling.eq_eq (left right : conn.Scaling) :
    conn.Scaling.Insts.CoreCmpPartialEqScaling.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.Scaling.Insts.CoreCmpPartialEqScaling.eq
  rfl

end fictionet_layer_tcp
