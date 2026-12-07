import FictionetLayerTcp.Groups.conn_Cc_Insts_CoreCmpPartialEqCc_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of Cc values follows the translated field comparisons. -/
theorem conn.Cc.eq_eq (left right : conn.Cc) :
    conn.Cc.Insts.CoreCmpPartialEqCc.eq left right =
      (do
    congestion.Cubic.Insts.CoreCmpPartialEqCubic.eq left.cubic right.cubic) := by
  unfold conn.Cc.Insts.CoreCmpPartialEqCc.eq
  rfl

end fictionet_layer_tcp
