import FictionetLayerTcp.Groups.conn_Ecn_Insts_CoreCmpPartialEqEcn_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.Ecn.eq_eq (left right : conn.Ecn) :
    conn.Ecn.Insts.CoreCmpPartialEqEcn.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.Ecn.Insts.CoreCmpPartialEqEcn.eq
  rfl

end fictionet_layer_tcp
