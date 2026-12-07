import FictionetLayerTcp.Groups.arrive_Conn_restore_time_wait
import Library

/-! # `Conn::restore_time_wait_at`, the one place proofs read it

`Conn::restore_time_wait_at self now` restores a saved `TIME-WAIT` incarnation
via `arrive.Conn.restore_time_wait` and checks `conn.Conn.time_wait_due` at
`now`:

- `keep`: `time_wait_due` answers `false` -> returns the restored row.
- `due`: `time_wait_due` answers `true` -> marks a `Normal` close report
  pending and closes the row via `arrive.Conn.close_row`.

`restore_time_wait_at_effect` states a run as `RestoreTimeWaitAtRun`. This is
the only file that unfolds `arrive.Conn.restore_time_wait_at`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.restore_time_wait_at` produces. -/
inductive RestoreTimeWaitAtRun (self : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  /-- Restored `TIME-WAIT` is not due yet at `now`: returns the restored row. -/
  | keep {restored : conn.Conn B E}
      (restore_ok : arrive.Conn.restore_time_wait iR iM eR eM self = ok restored)
      (not_due : conn.Conn.time_wait_due iR iM eR eM restored now = ok false) :
      RestoreTimeWaitAtRun self now restored
  /-- Restored `TIME-WAIT` is already due at `now`: marks a normal close report
  pending and closes the row. -/
  | due {restored closed : conn.Conn B E}
      (restore_ok : arrive.Conn.restore_time_wait iR iM eR eM self = ok restored)
      (is_due : conn.Conn.time_wait_due iR iM eR eM restored now = ok true)
      (close_ok : arrive.Conn.close_row iR iM eR eM
        { restored with
          reports :=
            { restored.reports with
              close := conn.CloseReport.Normal,
              pending := true } } = ok closed) :
      RestoreTimeWaitAtRun self now closed

/-- Every run of `arrive.Conn.restore_time_wait_at` produces the same row. -/
theorem RestoreTimeWaitAtRun.det {self : conn.Conn B E} {now : U64}
    {out1 out2 : conn.Conn B E}
    (h1 : RestoreTimeWaitAtRun iR iM eR eM self now out1)
    (h2 : RestoreTimeWaitAtRun iR iM eR eM self now out2) : out1 = out2 := by
  match h1 with
  | .keep (restore_ok := hr1) (not_due := hnd1) =>
    match h2 with
    | .keep (restore_ok := hr2) .. =>
      exact Library.ok_inj (hr1.symm.trans hr2)
    | .due (restore_ok := hr2) (is_due := hd2) .. =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hnd1.symm.trans hd2)
  | .due (restore_ok := hr1) (is_due := hd1) (close_ok := hc1) =>
    match h2 with
    | .keep (restore_ok := hr2) (not_due := hnd2) =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hd1.symm.trans hnd2)
    | .due (restore_ok := hr2) (close_ok := hc2) .. =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      exact Library.ok_inj (hc1.symm.trans hc2)

/-- Forward direction of `restore_time_wait_at_effect`. -/
theorem restore_time_wait_at_to_run {self out : conn.Conn B E} {now : U64}
    (h : arrive.Conn.restore_time_wait_at iR iM eR eM self now = ok out) :
    RestoreTimeWaitAtRun iR iM eR eM self now out := by
  unfold arrive.Conn.restore_time_wait_at at h
  obtain ⟨self1, hrestore, h⟩ := Library.bind_ok_inv h
  obtain ⟨due, hdue, h⟩ := Library.bind_ok_inv h
  cases due with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Library.ok_inj h
    exact .keep hrestore hdue
  | true =>
    simp only [↓reduceIte] at h
    exact .due hrestore hdue h

/-- Backward direction of `restore_time_wait_at_effect`. -/
theorem restore_time_wait_at_of_run {self out : conn.Conn B E} {now : U64}
    (run : RestoreTimeWaitAtRun iR iM eR eM self now out) :
    arrive.Conn.restore_time_wait_at iR iM eR eM self now = ok out := by
  unfold arrive.Conn.restore_time_wait_at
  match run with
  | .keep (restore_ok := hrestore) (not_due := hnd) =>
    simp only [hrestore, bind_ok, hnd, Bool.false_eq_true, ↓reduceIte]
  | .due (restore_ok := hrestore) (is_due := hd) (close_ok := hc) =>
    simp only [hrestore, bind_ok, hd, ↓reduceIte, hc]

/-- `arrive.Conn.restore_time_wait_at` succeeds with `out` iff
`RestoreTimeWaitAtRun` holds. -/
theorem restore_time_wait_at_effect (self : conn.Conn B E) (now : U64)
    (out : conn.Conn B E) :
    arrive.Conn.restore_time_wait_at iR iM eR eM self now = ok out ↔
      RestoreTimeWaitAtRun iR iM eR eM self now out :=
  ⟨restore_time_wait_at_to_run iR iM eR eM, restore_time_wait_at_of_run iR iM eR eM⟩

/-- When `time_wait_due` answers `false` after `restore_time_wait`,
`arrive.Conn.restore_time_wait_at` returns the restored row. -/
theorem restore_time_wait_at_keep_eq (self : conn.Conn B E) (now : U64)
    {restored : conn.Conn B E}
    (restore_ok : arrive.Conn.restore_time_wait iR iM eR eM self = ok restored)
    (not_due : conn.Conn.time_wait_due iR iM eR eM restored now = ok false) :
    arrive.Conn.restore_time_wait_at iR iM eR eM self now = ok restored :=
  restore_time_wait_at_of_run iR iM eR eM (.keep restore_ok not_due)

/-- When `time_wait_due` answers `true` after `restore_time_wait`,
`arrive.Conn.restore_time_wait_at` marks a normal close report pending and closes
the row. -/
theorem restore_time_wait_at_due_eq (self : conn.Conn B E) (now : U64)
    {restored : conn.Conn B E}
    (restore_ok : arrive.Conn.restore_time_wait iR iM eR eM self = ok restored)
    (is_due : conn.Conn.time_wait_due iR iM eR eM restored now = ok true) :
    arrive.Conn.restore_time_wait_at iR iM eR eM self now =
      arrive.Conn.close_row iR iM eR eM
        { restored with
          reports :=
            { restored.reports with
              close := conn.CloseReport.Normal,
              pending := true } } := by
  unfold arrive.Conn.restore_time_wait_at
  simp only [restore_ok, bind_ok, is_due, ↓reduceIte]

end TcpEffect
