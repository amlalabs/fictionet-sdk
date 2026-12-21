module

public import FictionetLayerTcp.Groups.conn_Conn_refresh_has_report
import Library

/-! # `Conn::take_report`, the one place proofs read it

Takes the next pending upward report from this row, if any.

`take_report_effect` states what the translation computes, exactly, as a
`TakeReportRun`: `reportNext` says which report goes, and each arm says what
is left. Proofs read and build runs through it. `take_report_eq` stays only
until its last user moves to `take_report_effect`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::take_report`. -/
theorem conn.Conn.take_report_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.take_report coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  if self.reports.pending
  then
    if self.reports.r1
    then
      let (cl, b) ←
        match self.reports.close with
        | conn.CloseReport.None => ok (conn.CloseReport.None, false)
        | conn.CloseReport.Normal => ok (conn.CloseReport.Normal, false)
        | conn.CloseReport.Aborted => ok (conn.CloseReport.Aborted, true)
        | conn.CloseReport.Refused => ok (conn.CloseReport.Refused, false)
        | conn.CloseReport.UserTimeout =>
          ok (conn.CloseReport.UserTimeout, false)
        | conn.CloseReport.Closing => ok (conn.CloseReport.Closing, false)
      if b
      then
        ok (some conn.Report.ExcessiveRetransmission,
          { self with reports := { self.reports with r1 := false } })
      else
        let b1 ←
          match cl with
          | conn.CloseReport.None => ok true
          | conn.CloseReport.Normal => ok false
          | conn.CloseReport.Aborted => ok false
          | conn.CloseReport.Refused => ok false
          | conn.CloseReport.UserTimeout => ok false
          | conn.CloseReport.Closing => ok false
        if b1
        then
          if self.reports.urgent
          then
            let self1 ←
              conn.Conn.refresh_has_report coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst
                { self with reports := { self.reports with urgent := false } }
            ok (some (conn.Report.Urgent self.reports.urgent_remaining), self1)
          else
            if self.reports.icmp.active
            then
              let self1 ←
                conn.Conn.refresh_has_report coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst
                  {
                    self
                      with
                      reports :=
                        { self.reports with icmp := conn.IcmpReport.NONE }
                  }
              ok (some (conn.Report.Icmp self.reports.icmp.ipv6
                self.reports.icmp.kind self.reports.icmp.code), self1)
            else
              if self.reports.r1
              then
                let self1 ←
                  conn.Conn.refresh_has_report coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst
                    { self with reports := { self.reports with r1 := false } }
                ok (some conn.Report.ExcessiveRetransmission, self1)
              else
                if self.reports.abandoned > 0#u64
                then
                  let self1 ←
                    conn.Conn.refresh_has_report coreconvertAsRefBSliceU8Inst
                      coreconvertAsMutBSliceU8Inst
                      coreconvertAsRefESliceRunInst
                      coreconvertAsMutESliceRunInst
                      {
                        self
                          with
                          reports := { self.reports with abandoned := 0#u64 }
                      }
                  ok (some (conn.Report.Abandoned self.reports.abandoned),
                    self1)
                else
                  ok (none,
                    {
                      self
                        with
                        reports := { self.reports with pending := false }
                    })
        else
          let self1 ←
            conn.Conn.refresh_has_report coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              {
                self
                  with
                  reports :=
                    { self.reports with close := conn.CloseReport.None }
              }
          match cl with
          | conn.CloseReport.None => ok (none, self1)
          | conn.CloseReport.Normal =>
            ok (some conn.Report.ClosedNormally, self1)
          | conn.CloseReport.Aborted => ok (some conn.Report.Aborted, self1)
          | conn.CloseReport.Refused => ok (some conn.Report.Refused, self1)
          | conn.CloseReport.UserTimeout =>
            ok (some conn.Report.UserTimeout, self1)
          | conn.CloseReport.Closing => ok (some conn.Report.Closing, self1)
    else
      let (cl, b) ←
        match self.reports.close with
        | conn.CloseReport.None => ok (conn.CloseReport.None, true)
        | conn.CloseReport.Normal => ok (conn.CloseReport.Normal, false)
        | conn.CloseReport.Aborted => ok (conn.CloseReport.Aborted, false)
        | conn.CloseReport.Refused => ok (conn.CloseReport.Refused, false)
        | conn.CloseReport.UserTimeout =>
          ok (conn.CloseReport.UserTimeout, false)
        | conn.CloseReport.Closing => ok (conn.CloseReport.Closing, false)
      if b
      then
        if self.reports.urgent
        then
          let self1 ←
            conn.Conn.refresh_has_report coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst
              { self with reports := { self.reports with urgent := false } }
          ok (some (conn.Report.Urgent self.reports.urgent_remaining), self1)
        else
          if self.reports.icmp.active
          then
            let self1 ←
              conn.Conn.refresh_has_report coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst
                {
                  self
                    with
                    reports :=
                      { self.reports with icmp := conn.IcmpReport.NONE }
                }
            ok (some (conn.Report.Icmp self.reports.icmp.ipv6
              self.reports.icmp.kind self.reports.icmp.code), self1)
          else
            if self.reports.r1
            then
              let self1 ←
                conn.Conn.refresh_has_report coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst
                  { self with reports := { self.reports with r1 := false } }
              ok (some conn.Report.ExcessiveRetransmission, self1)
            else
              if self.reports.abandoned > 0#u64
              then
                let self1 ←
                  conn.Conn.refresh_has_report coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst
                    {
                      self
                        with
                        reports := { self.reports with abandoned := 0#u64 }
                    }
                ok (some (conn.Report.Abandoned self.reports.abandoned), self1)
              else
                ok (none,
                  { self with reports := { self.reports with pending := false }
                  })
      else
        let self1 ←
          conn.Conn.refresh_has_report coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst
            {
              self
                with
                reports := { self.reports with close := conn.CloseReport.None }
            }
        match cl with
        | conn.CloseReport.None => ok (none, self1)
        | conn.CloseReport.Normal =>
          ok (some conn.Report.ClosedNormally, self1)
        | conn.CloseReport.Aborted => ok (some conn.Report.Aborted, self1)
        | conn.CloseReport.Refused => ok (some conn.Report.Refused, self1)
        | conn.CloseReport.UserTimeout =>
          ok (some conn.Report.UserTimeout, self1)
        | conn.CloseReport.Closing => ok (some conn.Report.Closing, self1)
  else ok (none, self)) := by
  unfold conn.Conn.take_report; rfl

inductive ReportNext where
  | idle
  | clearPending
  | r1BeforeAbort
  | close (report : conn.Report)
  | urgent
  | icmp
  | r1
  | abandoned

/-- Pending reports are read in order. A retransmission warning held with an
abort is delivered before the abort. -/
def reportNext (reports : conn.Reports) : ReportNext :=
  if !reports.pending then .idle
  else
    match reports.close with
    | .Aborted => if reports.r1 then .r1BeforeAbort else .close .Aborted
    | .Normal => .close .ClosedNormally
    | .Refused => .close .Refused
    | .UserTimeout => .close .UserTimeout
    | .Closing => .close .Closing
    | .None =>
      if reports.urgent then .urgent
      else if reports.icmp.active then .icmp
      else if reports.r1 then .r1
      else if reports.abandoned > 0#u64 then .abandoned
      else .clearPending

inductive TakeReportRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) : Option conn.Report → conn.Conn B E → Prop
  | idle (next : reportNext row.reports = .idle) :
      TakeReportRun bR bM eR eM row (none) (row)
  | clearPending (next : reportNext row.reports = .clearPending) :
      TakeReportRun bR bM eR eM row (none) ({ row with reports.pending := false })
  | r1BeforeAbort (next : reportNext row.reports = .r1BeforeAbort) :
      TakeReportRun bR bM eR eM row (some .ExcessiveRetransmission) ({ row with reports.r1 := false })
  | close {report : conn.Report} {after : conn.Conn B E} (next : reportNext row.reports = .close report)
      (refresh : conn.Conn.refresh_has_report bR bM eR eM { row with reports.close := .None } = ok after) :
      TakeReportRun bR bM eR eM row (some report) after
  | urgent {after : conn.Conn B E} (next : reportNext row.reports = .urgent)
      (refresh : conn.Conn.refresh_has_report bR bM eR eM { row with reports.urgent := false } = ok after) :
      TakeReportRun bR bM eR eM row (some (.Urgent row.reports.urgent_remaining)) after
  | icmp {after : conn.Conn B E} (next : reportNext row.reports = .icmp)
      (refresh : conn.Conn.refresh_has_report bR bM eR eM { row with reports.icmp := conn.IcmpReport.NONE } = ok after) :
      TakeReportRun bR bM eR eM row (some (.Icmp row.reports.icmp.ipv6 row.reports.icmp.kind row.reports.icmp.code)) after
  | r1 {after : conn.Conn B E} (next : reportNext row.reports = .r1)
      (refresh : conn.Conn.refresh_has_report bR bM eR eM { row with reports.r1 := false } = ok after) :
      TakeReportRun bR bM eR eM row (some .ExcessiveRetransmission) after
  | abandoned {after : conn.Conn B E} (next : reportNext row.reports = .abandoned)
      (refresh : conn.Conn.refresh_has_report bR bM eR eM { row with reports.abandoned := 0#u64 } = ok after) :
      TakeReportRun bR bM eR eM row (some (.Abandoned row.reports.abandoned)) after

theorem conn.Conn.take_report_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (report : Option conn.Report) (after : conn.Conn B E) :
    conn.Conn.take_report bR bM eR eM row = ok (report, after) ↔
      TakeReportRun bR bM eR eM row report after := by
  unfold conn.Conn.take_report
  cases pending : row.reports.pending
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact .idle (by simp [reportNext, pending])
    · intro run
      cases run <;> simp_all [reportNext]
  · cases closed : row.reports.close
    case None =>
      cases urgent : row.reports.urgent <;> cases icmp : row.reports.icmp.active <;>
        cases r1 : row.reports.r1 <;> by_cases abandoned : row.reports.abandoned > 0#u64 <;>
        simp only [↓reduceIte, Bool.false_eq_true, bind_ok, uncurry_apply_pair,
          pending, closed, urgent, r1, abandoned]
      all_goals
        constructor
        · intro run
          first
          | (obtain ⟨_, refresh, result⟩ := Library.bind_ok_inv run
             obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj result)
             first
             | exact .urgent (by simp [reportNext, pending, closed, urgent])
                 (by convert refresh using 2; cases row; simp_all)
             | exact .icmp (by simp [reportNext, pending, closed, urgent, icmp])
                 (by convert refresh using 2; cases row; simp_all)
             | exact .r1 (by simp [reportNext, pending, closed, urgent, icmp, r1])
                 (by convert refresh using 2; cases row; simp_all)
             | exact .abandoned (by simp [reportNext, pending, closed, urgent, icmp, r1, abandoned])
                 (by convert refresh using 2; cases row; simp_all))
          | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
             convert TakeReportRun.clearPending (bR := bR) (bM := bM) (eR := eR) (eM := eM)
               (row := row) (by simp [reportNext, pending, closed, urgent, icmp, r1, abandoned])
               using 1
             cases row; simp_all)
        · intro run
          cases run <;> simp_all [reportNext]
    all_goals
      cases r1 : row.reports.r1 <;>
        simp only [↓reduceIte, Bool.false_eq_true, bind_ok, uncurry_apply_pair,
          pending, closed, r1]
      all_goals
        constructor
        · intro run
          first
          | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
             convert TakeReportRun.r1BeforeAbort (bR := bR) (bM := bM) (eR := eR) (eM := eM)
               (row := row) (by simp [reportNext, pending, closed, r1]) using 1
             cases row; simp_all)
          | (obtain ⟨_, refresh, result⟩ := Library.bind_ok_inv run
             obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj result)
             exact .close (by simp [reportNext, pending, closed, r1])
               (by convert refresh using 2; cases row; simp_all))
        · intro run
          cases run <;> simp_all [reportNext]

end fictionet_layer_tcp

end
