import FictionetLayerTcp.Groups.conn_Opened_Insts_CoreCmpPartialEqOpened_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.Opened.eq_eq (left right : conn.Opened) :
    conn.Opened.Insts.CoreCmpPartialEqOpened.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.Opened.Insts.CoreCmpPartialEqOpened.eq
  rfl

end fictionet_layer_tcp
