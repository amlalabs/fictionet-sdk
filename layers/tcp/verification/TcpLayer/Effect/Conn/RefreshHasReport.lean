module

public import FictionetLayerTcp.Groups.conn_Conn_refresh_has_report
import all FictionetLayerTcp.Groups.conn_Conn_refresh_has_report

/-! # `Conn::refresh_has_report`, the one place proofs read it

Recomputes `reports.pending` from the pending report fields.

`refresh_has_report_eq` states what the translation computes, exactly. It is
the only proof that unfolds `conn.Conn.refresh_has_report`; every other
proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::refresh_has_report`. -/
theorem conn.Conn.refresh_has_report_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.refresh_has_report coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let b ←
    match self.reports.close with
    | conn.CloseReport.None => ok true
    | conn.CloseReport.Normal => ok false
    | conn.CloseReport.Aborted => ok false
    | conn.CloseReport.Refused => ok false
    | conn.CloseReport.UserTimeout => ok false
    | conn.CloseReport.Closing => ok false
  ok
    {
      self
        with
        reports :=
          {
            self.reports
              with
              pending :=
                (((((¬
                  b)
                  ||
                  self.reports.urgent)
                  ||
                  self.reports.icmp.active)
                  ||
                  self.reports.r1)
                  ||
                  (self.reports.abandoned
                  >
                  0#u64))
          }
    }) := by
  unfold conn.Conn.refresh_has_report; rfl

end fictionet_layer_tcp

end
