import FictionetLayerTcp.Groups.conn_CloseReport_Insts_CoreCmpPartialEqCloseReport_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.CloseReport.eq_eq (left right : conn.CloseReport) :
    conn.CloseReport.Insts.CoreCmpPartialEqCloseReport.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.CloseReport.Insts.CoreCmpPartialEqCloseReport.eq
  rfl

end fictionet_layer_tcp
