import FictionetLayerTcp.Groups.conn_Isn_Insts_CoreCmpPartialEqIsn_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.Isn.eq_eq (left right : conn.Isn) :
    conn.Isn.Insts.CoreCmpPartialEqIsn.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.Isn.Insts.CoreCmpPartialEqIsn.eq
  rfl

end fictionet_layer_tcp
