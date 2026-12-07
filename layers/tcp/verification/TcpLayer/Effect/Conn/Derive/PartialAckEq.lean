import FictionetLayerTcp.Groups.conn_PartialAck_Insts_CoreCmpPartialEqPartialAck_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.PartialAck.eq_eq (left right : conn.PartialAck) :
    conn.PartialAck.Insts.CoreCmpPartialEqPartialAck.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.PartialAck.Insts.CoreCmpPartialEqPartialAck.eq
  rfl

end fictionet_layer_tcp
