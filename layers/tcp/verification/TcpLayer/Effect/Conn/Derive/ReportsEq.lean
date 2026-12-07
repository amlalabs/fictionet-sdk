import FictionetLayerTcp.Groups.conn_Reports_Insts_CoreCmpPartialEqReports_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of Reports values follows the translated field comparisons. -/
theorem conn.Reports.eq_eq (left right : conn.Reports) :
    conn.Reports.Insts.CoreCmpPartialEqReports.eq left right =
      (do
    if left.urgent = right.urgent
    then
      if left.urgent_remaining = right.urgent_remaining
      then
        if left.r1 = right.r1
        then
          if left.abandoned = right.abandoned
          then
            if left.pending = right.pending
            then
              let b ←
                conn.CloseReport.Insts.CoreCmpPartialEqCloseReport.eq left.close
                  right.close
              if b
              then
                conn.IcmpReport.Insts.CoreCmpPartialEqIcmpReport.eq left.icmp
                  right.icmp
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false) := by
  unfold conn.Reports.Insts.CoreCmpPartialEqReports.eq
  rfl

end fictionet_layer_tcp
