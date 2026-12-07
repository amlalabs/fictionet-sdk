import FictionetLayerTcp.Groups.conn_IcmpReport_Insts_CoreCmpPartialEqIcmpReport_eq

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of IcmpReport values follows the translated field comparisons. -/
theorem conn.IcmpReport.eq_eq (left right : conn.IcmpReport) :
    conn.IcmpReport.Insts.CoreCmpPartialEqIcmpReport.eq left right =
      (do
    if left.active = right.active
    then
      if left.ipv6 = right.ipv6
      then
        if left.kind = right.kind
        then ok (left.code = right.code)
        else ok false
      else ok false
    else ok false) := by
  unfold conn.IcmpReport.Insts.CoreCmpPartialEqIcmpReport.eq
  rfl

end fictionet_layer_tcp
