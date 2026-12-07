import FictionetLayerTcp.Groups.conn_ReportSwitch_Insts_CoreCmpPartialEqReportSwitch_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality compares the two discriminants. -/
theorem conn.ReportSwitch.eq_eq (left right : conn.ReportSwitch) :
    conn.ReportSwitch.Insts.CoreCmpPartialEqReportSwitch.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := by
  unfold conn.ReportSwitch.Insts.CoreCmpPartialEqReportSwitch.eq
  rfl

end fictionet_layer_tcp
