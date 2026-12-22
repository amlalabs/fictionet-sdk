module

public import FictionetSimd
import all FictionetSimd.Groups.plain_load
import all FictionetSimd.Groups.plain_store

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_simd

namespace SimdSpec

/-- A successful load returns exactly the requested slice. If the interval
does not fit, the result is `none`, including when the end would overflow. -/
@[step] theorem load_spec (N : Usize) (bytes : Slice U8) (pos : Usize) :
    plain.load N bytes pos ⦃ r =>
      if pos.val + N.val ≤ bytes.val.length then
        ∃ value, r = some value ∧ value.val = bytes.val.slice pos.val (pos.val + N.val)
      else r = none ⦄ := by
  rw [plain.load]
  split
  · rename_i hout
    have h : ¬ pos.val + N.val ≤ bytes.val.length := by scalar_tac
    simp [h]
  · rename_i hin
    step as ⟨remaining, hr⟩
    split
    · rename_i hshort
      have h : ¬ pos.val + N.val ≤ bytes.val.length := by scalar_tac
      simp [h]
    · rename_i hroom
      have h : pos.val + N.val ≤ bytes.val.length := by scalar_tac
      step as ⟨out, back, hout, hback⟩
      step as ⟨stop, hstop⟩
      step as ⟨part, hpart, hplen⟩
      have hfit : part.val.length = N.val := by scalar_tac
      step as ⟨copied, hcopied⟩
      simp [h, hback, hcopied, Array.from_slice_val _ _ hfit, hpart, hstop]

/-- A successful store replaces exactly the requested interval. An out-of-range
request returns the original slice and no success value. -/
@[step] theorem store_spec {N : Usize} (bytes : Slice U8) (pos : Usize) (value : plain.Bytes N) :
    plain.store bytes pos value ⦃ r =>
      if pos.val + N.val ≤ bytes.val.length then
        r.1 = some () ∧ r.2.val = bytes.val.setSlice! pos.val value.val
      else r = (none, bytes) ⦄ := by
  rw [plain.store]
  split
  · rename_i hout
    have h : ¬ pos.val + N.val ≤ bytes.val.length := by scalar_tac
    simp [h]
  · rename_i hin
    step as ⟨remaining, hr⟩
    split
    · rename_i hshort
      have h : ¬ pos.val + N.val ≤ bytes.val.length := by scalar_tac
      simp [h]
    · rename_i hroom
      have h : pos.val + N.val ≤ bytes.val.length := by scalar_tac
      step as ⟨stop, hstop⟩
      step as ⟨part, back, hpart, hplen, hback⟩
      step as ⟨source, hsource⟩
      step as ⟨copied, hcopied⟩
      · simp [hplen, hstop, Slice.length, hsource, Array.val_to_slice]
      · simp only [h, ↓reduceIte, hback, Slice.setSlice!_val, hcopied,
          hsource, Array.val_to_slice]

end SimdSpec
