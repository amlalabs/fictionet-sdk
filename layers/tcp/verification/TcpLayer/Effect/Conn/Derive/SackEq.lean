import FictionetLayerTcp.Groups.conn_Sack_Insts_CoreCmpPartialEqSack_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.Sack.eq_eq (left right : conn.Sack) :
    conn.Sack.Insts.CoreCmpPartialEqSack.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.Sack.Insts.CoreCmpPartialEqSack.eq
  rfl

end fictionet_layer_tcp
