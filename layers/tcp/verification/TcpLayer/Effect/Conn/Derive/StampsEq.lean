import FictionetLayerTcp.Groups.conn_Stamps_Insts_CoreCmpPartialEqStamps_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.Stamps.eq_eq (left right : conn.Stamps) :
    conn.Stamps.Insts.CoreCmpPartialEqStamps.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.Stamps.Insts.CoreCmpPartialEqStamps.eq
  rfl

end fictionet_layer_tcp
