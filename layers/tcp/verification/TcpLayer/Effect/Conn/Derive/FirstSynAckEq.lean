import FictionetLayerTcp.Groups.conn_FirstSynAck_Insts_CoreCmpPartialEqFirstSynAck_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.FirstSynAck.eq_eq (left right : conn.FirstSynAck) :
    conn.FirstSynAck.Insts.CoreCmpPartialEqFirstSynAck.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.FirstSynAck.Insts.CoreCmpPartialEqFirstSynAck.eq
  rfl

end fictionet_layer_tcp
