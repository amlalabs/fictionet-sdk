import FictionetLayerTcp.Groups.conn_Nagle_Insts_CoreCmpPartialEqNagle_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.Nagle.eq_eq (left right : conn.Nagle) :
    conn.Nagle.Insts.CoreCmpPartialEqNagle.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.Nagle.Insts.CoreCmpPartialEqNagle.eq
  rfl

end fictionet_layer_tcp
