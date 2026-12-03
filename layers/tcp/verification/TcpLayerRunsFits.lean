import TcpLayerTopDataRuns

/-! # Totality of `assemble.Runs.fits`

`fits` answers whether a range can be recorded in a run table: a place is
free, or the range touches the run it would merge with. It always answers
when the run count is within the table.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerRunsFits

open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataRing (usize_max_eq)

theorem assemble_first_from_ok (rows : Slice assemble.Run) (len : Usize) (at_ : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ i : Usize, assemble.first_from rows len at_ = ok i ∧ i.val ≤ len.val := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  unfold assemble.first_from
  have h1v : (1#usize).val = 1 := rfl
  have hloop : ∀ (fuel : Nat) (k : Usize),
      k.val ≤ len.val → len.val - k.val ≤ fuel →
      ∃ i, assemble.first_from_loop rows len at_ k = ok i ∧ i.val ≤ len.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk hfuel
      unfold assemble.first_from_loop
      have hge : ¬ (k < len) := fun hlt => by have : k.val < len.val := hlt; omega
      simp only [hge, ↓reduceIte]
      exact ⟨len, rfl, Nat.le_refl _⟩
    | succ fuel ih =>
      intro k hk hfuel
      unfold assemble.first_from_loop
      by_cases hlt : k < len
      · have hltv : k.val < len.val := hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rows k (by omega))
        rw [hr, bind_ok]
        by_cases hge : r.«end» >= at_
        · simp only [hge, ↓reduceIte]
          exact ⟨k, rfl, hk⟩
        · simp only [hge, ↓reduceIte]
          obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
            (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
          rw [hk1, bind_ok]
          exact ih k1 (by omega) (by omega)
      · simp only [hlt, ↓reduceIte]
        exact ⟨len, rfl, Nat.le_refl _⟩
  have h0v : (0#usize).val = 0 := rfl
  exact hloop len.val 0#usize (by omega) (by omega)

theorem assemble_fits_ok (rows : Slice assemble.Run) (len : Usize) (start stop : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ b, assemble.fits rows len start stop = ok b := by
  unfold assemble.fits
  by_cases hfree : len < Slice.len rows
  · simp only [hfree, ↓reduceIte]
    exact ⟨true, rfl⟩
  · simp only [hfree, ↓reduceIte]
    obtain ⟨i, hi, -⟩ := assemble_first_from_ok rows len start hlen
    rw [hi, bind_ok]
    by_cases hin : i < len
    · have hinv : i.val < len.val := hin
      simp only [hin, ↓reduceIte]
      obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rows i (by omega))
      rw [hr, bind_ok]
      exact ⟨_, rfl⟩
    · simp only [hin, ↓reduceIte]
      exact ⟨false, rfl⟩

/-- `fits` answers for a run table whose count is within its places. -/
theorem runs_fits_ok {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (start stop : U64)
    (hlen : r.len.val ≤ (lw.view r.rows).length) :
    ∃ b, assemble.Runs.fits eR eM r start stop = ok b := by
  unfold assemble.Runs.fits
  rw [lw.as_ref, bind_ok]
  exact assemble_fits_ok (lw.view r.rows) r.len start stop hlen

end TcpLayerRunsFits

#print axioms TcpLayerRunsFits.runs_fits_ok
