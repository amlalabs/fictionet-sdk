module

public import FictionetLayerTcp.Groups.conn_Conn_set_reports
import Library
import all FictionetLayerTcp.Groups.conn_Conn_set_reports

/-! # `Conn::set_reports`, the one place proofs read it

Enables or disables asynchronous `ERROR_REPORT` notifications (SHLD-20).

`set_reports_eq` states what the translation computes, exactly. It is the
only proof that unfolds `conn.Conn.set_reports`; every other proof rewrites
with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_reports`. -/
theorem conn.Conn.set_reports_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (enabled : Bool) :
  conn.Conn.set_reports coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self enabled = (do
  let b ←
    match self.settings.reports with
    | conn.ReportSwitch.Off => ok true
    | conn.ReportSwitch.On => ok false
  let i ←
    if enabled && b
    then
      ok
        {
          self.incarnation
            with
            retrans := { self.incarnation.retrans with r1_advised := false }
        }
    else ok self.incarnation
  if enabled
  then
    ok
      {
        self
          with
          incarnation := i,
          settings := { self.settings with reports := conn.ReportSwitch.On }
      }
  else
    ok
      {
        self
          with
          incarnation := i,
          settings := { self.settings with reports := conn.ReportSwitch.Off }
      }) := by
  unfold conn.Conn.set_reports; rfl

/-- Enabling reports after they were disabled restarts negative advice. -/
inductive SetReportsRun {B E : Type} (row : conn.Conn B E) : Bool → conn.Conn B E → Prop
  | disabled : SetReportsRun row false { row with settings.reports := .Off }
  | retained (enabledBefore : row.settings.reports = .On) : SetReportsRun row true row
  | enabled (disabledBefore : row.settings.reports = .Off) :
      SetReportsRun row true
        { row with settings.reports := .On, incarnation.retrans.r1_advised := false }

theorem conn.Conn.set_reports_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (enabled : Bool) (after : conn.Conn B E) :
    conn.Conn.set_reports bR bM eR eM row enabled = ok after ↔ SetReportsRun row enabled after := by
  rw [conn.Conn.set_reports_eq]
  constructor
  · intro run
    cases enabled
    · have result : ok { row with settings.reports := .Off } = ok after := by
        cases before : row.settings.reports <;> simpa only [before, bind_ok, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] using run
      obtain rfl := Library.ok_inj result
      exact .disabled
    · cases before : row.settings.reports
      · simp only [before, bind_ok, Bool.true_and, ↓reduceIte] at run
        obtain rfl := Library.ok_inj run
        exact .enabled (disabledBefore := before)
      · simp only [before, bind_ok, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at run
        have same : ({ row with settings.reports := .On } : conn.Conn B E) = row := by rw [← before]
        rw [same] at run
        obtain rfl := Library.ok_inj run
        exact .retained (enabledBefore := before)
  · intro run
    match run with
    | .disabled =>
      cases before : row.settings.reports <;>
        simp only [bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | .enabled (disabledBefore := before) =>
      simp only [before, bind_ok, Bool.true_and, ↓reduceIte]
    | .retained (enabledBefore := before) =>
      have same : ({ row with settings.reports := .On } : conn.Conn B E) = row := by rw [← before]
      simp only [before, bind_ok, Bool.true_and, Bool.false_eq_true, ↓reduceIte, same]

end fictionet_layer_tcp

end
