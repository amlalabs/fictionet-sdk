import FictionetLayerTcp
import Library
import TcpLayer.Effect.Assemble.FitsSlice

/-! # `Runs::fits`, the one place proofs read it

Whether a range `start..stop` would be recorded in a table of runs: a place is
free (`free`); or every place is taken and the first run that ends at or past
`start` exists and `stop` reaches its start (`touch`, answering whether it
does); or every place is taken and no run ends at or past `start` (`past`).

`runs_fits_effect` states a run as `RunsFitsRun`. It is the only proof that unfolds
`assemble.Runs.fits`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

open Library (bind_ok_inv)

variable {E : Type} (eR : core.convert.AsRef E (Slice assemble.Run))
  (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `Runs::fits` answered for `start..stop` on the table `runs`. -/
inductive RunsFitsRun (runs : assemble.Runs E) (start stop : U64) : Bool → Prop
  /-- A place is free. -/
  | free {rows : Slice assemble.Run}
      (asRef : eR.as_ref runs.rows = ok rows)
      (place : runs.len < Slice.len rows) :
      RunsFitsRun runs start stop true
  /-- Every place is taken; the first run ending at or past `start` is `run`. -/
  | touch {rows : Slice assemble.Run} {i : Usize} {run : assemble.Run}
      (asRef : eR.as_ref runs.rows = ok rows)
      (full : ¬ runs.len < Slice.len rows)
      (first : assemble.first_from rows runs.len start = ok i)
      (found : i < runs.len)
      (index : Slice.index_usize rows i = ok run) :
      RunsFitsRun runs start stop (decide (stop ≥ run.start))
  /-- Every place is taken and no run ends at or past `start`. -/
  | past {rows : Slice assemble.Run} {i : Usize}
      (asRef : eR.as_ref runs.rows = ok rows)
      (full : ¬ runs.len < Slice.len rows)
      (first : assemble.first_from rows runs.len start = ok i)
      (atOrPast : ¬ i < runs.len) :
      RunsFitsRun runs start stop false

theorem runs_fits_to_run {runs : assemble.Runs E} {start stop : U64} {b : Bool}
    (h : assemble.Runs.fits eR eM runs start stop = ok b) :
    RunsFitsRun eR runs start stop b := by
  unfold assemble.Runs.fits at h
  obtain ⟨rows, asRef, h⟩ := bind_ok_inv h
  match (fits_slice_effect rows runs.len start stop b).mp h with
  | .free (place := place) .. => exact .free asRef place
  | .touch (full := full) (first := first) (found := found) (index := index) .. =>
    exact .touch asRef full first found index
  | .past (full := full) (first := first) (atOrPast := atOrPast) .. =>
    exact .past asRef full first atOrPast

theorem runs_fits_of_run {runs : assemble.Runs E} {start stop : U64} {b : Bool}
    (run : RunsFitsRun eR runs start stop b) :
    assemble.Runs.fits eR eM runs start stop = ok b := by
  unfold assemble.Runs.fits
  match run with
  | .free (asRef := asRef) (place := place) .. =>
    rw [asRef, bind_ok]
    exact (fits_slice_effect _ runs.len start stop true).mpr (.free place)
  | .touch (asRef := asRef) (full := full) (first := first) (found := found) (index := index) .. =>
    rw [asRef, bind_ok]
    exact (fits_slice_effect _ runs.len start stop _).mpr (.touch full first found index)
  | .past (asRef := asRef) (full := full) (first := first) (atOrPast := atOrPast) .. =>
    rw [asRef, bind_ok]
    exact (fits_slice_effect _ runs.len start stop false).mpr (.past full first atOrPast)

/-- `Runs::fits`, stated once: a run answers `b` exactly when `RunsFitsRun` says so. -/
theorem runs_fits_effect (runs : assemble.Runs E) (start stop : U64) (b : Bool) :
    assemble.Runs.fits eR eM runs start stop = ok b ↔ RunsFitsRun eR runs start stop b :=
  ⟨runs_fits_to_run eR eM, runs_fits_of_run eR eM⟩

end TcpEffect
