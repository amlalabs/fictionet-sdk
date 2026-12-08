import FictionetLayerTcp
import Pool
import Library
import TcpLayer.Effect.Assemble.Fits
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen

/-! # `Runs::fits` answers on a table within its rows (`TcpLayerTopDataRunsFits`)

`fits_total`: on a table whose count is within its rows, `fits` answers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopDataRunsFits

/-- On a table whose count is within its rows, `fits` answers. -/
theorem fits_total {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} (lw : PoolProofs.Lawful eR eM)
    (runs : assemble.Runs E) (start stop : U64)
    (hlen : runs.len.val ≤ (lw.view runs.rows).length) :
    ∃ b, assemble.Runs.fits eR eM runs start stop = ok b := by
  by_cases place : runs.len < Slice.len (lw.view runs.rows)
  · exact ⟨true, (TcpEffect.runs_fits_effect eR eM runs start stop true).mpr
      (.free (lw.as_ref runs.rows) place)⟩
  · obtain ⟨i, first, hi, -, -⟩ :=
      TcpLayerTopDataRunsMem.first_from_mem_spec (lw.view runs.rows) runs.len start hlen
    by_cases found : i < runs.len
    · have hil : i.val < (lw.view runs.rows).length := by
        have : i.val < runs.len.val := found
        omega
      obtain ⟨run, index, -⟩ := Library.ok_of_spec (Slice.index_usize_spec (lw.view runs.rows) i hil)
      exact ⟨_, (TcpEffect.runs_fits_effect eR eM runs start stop _).mpr
        (.touch (lw.as_ref runs.rows) place first found index)⟩
    · exact ⟨false, (TcpEffect.runs_fits_effect eR eM runs start stop false).mpr
        (.past (lw.as_ref runs.rows) place first found)⟩

/-- When `fits` answers `false` on a valid table, no octet of `start..stop` is held. -/
theorem fits_false_not_inBoard {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (runs : assemble.Runs E) (start stop : U64) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lw runs lo hi)
    (hfits : assemble.Runs.fits eR eM runs start stop = ok false)
    (q : Nat) (h1 : start.val ≤ q) (h2 : q < stop.val) :
    ¬ TcpLayerTopDataRunsMem.inBoard (TcpLayerSackInv.boardOf (lw.view runs.rows) runs.len) q := by
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
  intro hmem
  rw [TcpLayerTopDataRunsMem.inBoard_iff_slice_idx hok.le_len] at hmem
  obtain ⟨k, hk_lt, hks, hke⟩ := hmem
  have hkl : k < (lw.view runs.rows).val.length := Nat.lt_of_lt_of_le hk_lt hok.le_len
  have hrun := (TcpEffect.runs_fits_effect eR eM runs start stop false).mp hfits
  generalize hb : false = b at hrun
  match hrun with
  | .free .. => cases hb
  | .touch (asRef := asRef) (first := first) (found := found) (index := index) .. =>
    have hrows := Library.ok_inj (asRef.symm.trans (lw.as_ref runs.rows))
    subst hrows
    obtain ⟨i', hfirst', -, hprev, -⟩ :=
      TcpLayerTopDataRunsMem.first_from_mem_spec (lw.view runs.rows) runs.len start hok.le_len
    have hi_eq := Library.ok_inj (hfirst'.symm.trans first)
    subst hi_eq
    have hilt : i'.val < runs.len.val := found
    have hil : i'.val < (lw.view runs.rows).val.length := Nat.lt_of_lt_of_le hilt hok.le_len
    obtain ⟨r', hr', hr'v⟩ := Library.ok_of_spec (Slice.index_usize_spec (lw.view runs.rows) i' hil)
    have hreq := Library.ok_inj (hr'.symm.trans index)
    subst hreq
    have hrun_eq : (lw.view runs.rows).val[i'.val]'hil = r' := by simpa using hr'v.symm
    have hnotge : ¬ (stop ≥ r'.start) := by
      intro hge
      have : decide (stop ≥ r'.start) = true := decide_eq_true hge
      rw [← hb] at this
      cases this
    have hstop_lt : stop.val < r'.start.val := by
      have : ¬ (r'.start.val ≤ stop.val) := hnotge
      omega
    by_cases hki : k < i'.val
    · have := hprev k hki hkl
      omega
    · have hmono := TcpLayerTopDataRunsMem.sliceRunsOk_start_mono hok (by omega : i'.val ≤ k) hk_lt
      rw [hrun_eq] at hmono
      omega
  | .past (asRef := asRef) (first := first) (atOrPast := atOrPast) .. =>
    have hrows := Library.ok_inj (asRef.symm.trans (lw.as_ref runs.rows))
    subst hrows
    obtain ⟨i', hfirst', hi'_le, hprev, -⟩ :=
      TcpLayerTopDataRunsMem.first_from_mem_spec (lw.view runs.rows) runs.len start hok.le_len
    have hi_eq := Library.ok_inj (hfirst'.symm.trans first)
    subst hi_eq
    have hge : ¬ (i'.val < runs.len.val) := atOrPast
    have := hprev k (by omega) hkl
    omega

end TcpLayerTopDataRunsFits
