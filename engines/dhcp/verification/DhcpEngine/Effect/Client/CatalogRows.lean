import FictionetEngineDhcp.Groups.fallback_row_loop
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.FallbackRow
import DhcpEngine.Effect.Client.ClientDefault
import DhcpEngine.Effect.Client.CodesAdd

/-! # `catalog_rows`, the one place proofs read it

Form: not yet the method's form: `catalog_rows_loop_ok` states only that the loop answers, with the length it reads.

The codes of the catalog the client has a value for. With no default rows
the loop answers from every start (`catalog_rows_loop_ok`), the only proof
that unfolds `catalog_rows_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

theorem catalog_slice_len : (Slice.len (Array.to_slice CATALOG)).val = 8 := by simp

/-- With no default rows, the loop of `catalog_rows` answers. -/
theorem catalog_rows_loop_ok (defaults : Slice Parameter) (hlen : Slice.len defaults = 0#usize)
    (h : HostContext) :
    ∀ k (rows : Codes) (i : Usize), 8 - i.val = k →
      ∃ r, catalog_rows_loop defaults h rows i = ok r := by
  intro k
  induction k with
  | zero =>
    intro rows i hk
    unfold catalog_rows_loop
    have hs : lift (Array.to_slice CATALOG) = ok (Array.to_slice CATALOG) := rfl
    have hc : ¬ (i < Slice.len (Array.to_slice CATALOG)) := by
      have := catalog_slice_len; scalar_tac
    rw [hs, bind_ok]
    simp only [hc, ↓reduceIte]
    exact ⟨rows, rfl⟩
  | succ k ih =>
    intro rows i hk
    unfold catalog_rows_loop
    have hs : lift (Array.to_slice CATALOG) = ok (Array.to_slice CATALOG) := rfl
    have hc : i < Slice.len (Array.to_slice CATALOG) := by
      have := catalog_slice_len; scalar_tac
    rw [hs, bind_ok]
    simp only [hc, ↓reduceIte]
    have hidx : Array.index_usize CATALOG i ⦃ fun _ => True ⦄ := by
      step*
    obtain ⟨code, hcode, -⟩ := ok_of_spec hidx
    rw [hcode, bind_ok, fallback_row_of_empty defaults hlen, bind_ok, hlen]
    obtain ⟨o, ho⟩ := client_default_ok h code
    have hge : (0#usize : Usize) >= 0#usize := by scalar_tac
    simp only [hge, ↓reduceIte, ho, bind_ok]
    have hi1 : (i + 1#usize : Result Usize) ⦃ fun j => j.val = i.val + 1 ⦄ := by
      step*
    obtain ⟨j, hj, hjv⟩ := ok_of_spec hi1
    have hk' : 8 - j.val = k := by have := catalog_slice_len; scalar_tac
    cases o with
    | none =>
      simp only [bind_ok, hj]
      exact ih rows j hk'
    | some _ =>
      obtain ⟨rows1, hr1⟩ := codes_add_ok rows code
      simp only [hr1, bind_ok, hj]
      exact ih rows1 j hk'

end DhcpEffect
