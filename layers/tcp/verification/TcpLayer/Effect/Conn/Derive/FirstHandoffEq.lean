import FictionetLayerTcp.Groups.conn_FirstHandoff_Insts_CoreCmpPartialEqFirstHandoff_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.FirstHandoff.eq_eq (left right : conn.FirstHandoff) :
    conn.FirstHandoff.Insts.CoreCmpPartialEqFirstHandoff.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.FirstHandoff.Insts.CoreCmpPartialEqFirstHandoff.eq
  rfl

end fictionet_layer_tcp
