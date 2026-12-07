import FictionetLayerTcp.Groups.conn_Report

open Aeneas Aeneas.Std Result
namespace fictionet_layer_tcp

/-- Equality of Report values follows the translated field comparisons. -/
theorem conn.Report.eq_eq (left right : conn.Report) :
    conn.Report.Insts.CoreCmpPartialEqReport.eq left right =
      (do
    let leftTag := read_discriminant left
    let rightTag := read_discriminant right
    if leftTag = rightTag
    then
      match left with
      | conn.Report.ClosedNormally => ok true
      | conn.Report.Aborted => ok true
      | conn.Report.Refused => ok true
      | conn.Report.UserTimeout => ok true
      | conn.Report.Closing => ok true
      | conn.Report.Icmp leftPayload __self_1 __self_2 =>
        match right with
        | conn.Report.ClosedNormally => ok true
        | conn.Report.Aborted => ok true
        | conn.Report.Refused => ok true
        | conn.Report.UserTimeout => ok true
        | conn.Report.Closing => ok true
        | conn.Report.Icmp rightPayload __arg1_1 __arg1_2 =>
          let b ← core.cmp.impls.PartialEqBool.eq leftPayload rightPayload
          if b
          then
            let b1 ← lift (core.cmp.impls.PartialEqU8.eq __self_1 __arg1_1)
            if b1
            then lift (core.cmp.impls.PartialEqU8.eq __self_2 __arg1_2)
            else ok false
          else ok false
        | conn.Report.ExcessiveRetransmission => ok true
        | conn.Report.Urgent _ => ok true
        | conn.Report.Abandoned _ => ok true
      | conn.Report.ExcessiveRetransmission => ok true
      | conn.Report.Urgent leftPayload =>
        match right with
        | conn.Report.ClosedNormally => ok true
        | conn.Report.Aborted => ok true
        | conn.Report.Refused => ok true
        | conn.Report.UserTimeout => ok true
        | conn.Report.Closing => ok true
        | conn.Report.Icmp _ _ _ => ok true
        | conn.Report.ExcessiveRetransmission => ok true
        | conn.Report.Urgent rightPayload =>
          lift (core.cmp.impls.PartialEqU64.eq leftPayload rightPayload)
        | conn.Report.Abandoned _ => ok true
      | conn.Report.Abandoned leftPayload =>
        match right with
        | conn.Report.ClosedNormally => ok true
        | conn.Report.Aborted => ok true
        | conn.Report.Refused => ok true
        | conn.Report.UserTimeout => ok true
        | conn.Report.Closing => ok true
        | conn.Report.Icmp _ _ _ => ok true
        | conn.Report.ExcessiveRetransmission => ok true
        | conn.Report.Urgent _ => ok true
        | conn.Report.Abandoned rightPayload =>
          lift (core.cmp.impls.PartialEqU64.eq leftPayload rightPayload)
    else ok false) := by
  unfold conn.Report.Insts.CoreCmpPartialEqReport.eq
  rfl

end fictionet_layer_tcp
