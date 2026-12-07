import FictionetLayerTcp.Groups.conn_KeepAlive_Insts_CoreCmpPartialEqKeepAlive_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.KeepAlive.eq_eq (left right : conn.KeepAlive) :
    conn.KeepAlive.Insts.CoreCmpPartialEqKeepAlive.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.KeepAlive.Insts.CoreCmpPartialEqKeepAlive.eq
  rfl

end fictionet_layer_tcp
