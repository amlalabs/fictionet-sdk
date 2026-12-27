import FictionetLayerTcp
import Library

/-! # `assemble::fits`, the one place proofs read it

Whether a range `start..stop` would be recorded in a slice of `len` runs: a
place is free (`free`); or every place is taken and the first run that ends at
or past `start` exists and `stop` reaches its start (`touch`, answering whether
it does); or every place is taken and no run ends at or past `start` (`past`).

`fits_slice_effect` states a run as `FitsSliceRun`. It is the only proof that
unfolds `assemble.fits`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

open Library (bind_ok_inv ok_inj)

/-- What a run of `assemble.fits` answered for `start..stop` on `rows` of length `len`. -/
inductive FitsSliceRun (rows : Slice assemble.Run) (len : Usize) (start stop : U64) : Bool → Prop
  /-- A place is free. -/
  | free (place : len < Slice.len rows) :
      FitsSliceRun rows len start stop true
  /-- Every place is taken; the first run ending at or past `start` is `run`. -/
  | touch {i : Usize} {run : assemble.Run}
      (full : ¬ len < Slice.len rows)
      (first : assemble.first_from rows len start = ok i)
      (found : i < len)
      (index : Slice.index_usize rows i = ok run) :
      FitsSliceRun rows len start stop (decide (stop ≥ run.start))
  /-- Every place is taken and no run ends at or past `start`. -/
  | past {i : Usize}
      (full : ¬ len < Slice.len rows)
      (first : assemble.first_from rows len start = ok i)
      (atOrPast : ¬ i < len) :
      FitsSliceRun rows len start stop false

theorem fits_slice_to_run {rows : Slice assemble.Run} {len : Usize} {start stop : U64} {b : Bool}
    (h : assemble.fits rows len start stop = ok b) : FitsSliceRun rows len start stop b := by
  unfold assemble.fits at h
  dsimp only at h
  split at h
  · rename_i place
    cases ok_inj h
    exact .free place
  · rename_i full
    obtain ⟨i, first, h⟩ := bind_ok_inv h
    split at h
    · rename_i found
      obtain ⟨run, index, h⟩ := bind_ok_inv h
      cases ok_inj h
      exact .touch full first found index
    · rename_i atOrPast
      cases ok_inj h
      exact .past full first atOrPast

theorem fits_slice_of_run {rows : Slice assemble.Run} {len : Usize} {start stop : U64} {b : Bool}
    (run : FitsSliceRun rows len start stop b) : assemble.fits rows len start stop = ok b := by
  unfold assemble.fits
  dsimp only
  match run with
  | .free (place := place) .. => simp only [place, ↓reduceIte]
  | .touch (full := full) (first := first) (found := found) (index := index) .. =>
    simp only [full, ↓reduceIte, first, bind_ok, found, index]
  | .past (full := full) (first := first) (atOrPast := atOrPast) .. =>
    simp only [full, ↓reduceIte, first, bind_ok, atOrPast]

/-- `assemble.fits`, stated once: a run answers `b` exactly when `FitsSliceRun` says so. -/
theorem fits_slice_effect (rows : Slice assemble.Run) (len : Usize) (start stop : U64) (b : Bool) :
    assemble.fits rows len start stop = ok b ↔ FitsSliceRun rows len start stop b :=
  ⟨fits_slice_to_run, fits_slice_of_run⟩

/-- The table method reads its slice and uses the same fit check. -/
theorem runs_fits_eq {E : Type} (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (runs : assemble.Runs E)
    (start stop : U64) {rows : Slice assemble.Run} (read : eR.as_ref runs.rows = ok rows) :
    assemble.Runs.fits eR eM runs start stop = assemble.fits rows runs.len start stop := by
  unfold assemble.Runs.fits
  rw [read, bind_ok]

end TcpEffect
