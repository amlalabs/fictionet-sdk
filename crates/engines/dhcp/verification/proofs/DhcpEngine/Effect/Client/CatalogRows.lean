import FictionetEngineDhcp.Groups.fallback_row_loop
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.FallbackRow
import DhcpEngine.Effect.Client.ClientDefault
import DhcpEngine.Effect.Client.CodesAdd
import FictionetEngineDhcp.Groups.CATALOG
import FictionetEngineDhcp.Groups.catalog_rows_loop

/-! # `catalog_rows`, the one place proofs read it

Form: Run + iff (`CatalogRowsRun`, `catalog_rows_loop_effect`).

The codes of the catalog the client has a value for: for each catalog code
no default row holds (`fallback_row`), the client's own default
(`client_default`); a code with one is added (`Codes::add`).
`catalog_rows_loop_effect` states the loop's run and is the only proof that
unfolds `catalog_rows_loop`; `catalog_rows_loop_ok` (the loop answers from every start) is read from it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

theorem catalog_slice_len : (Slice.len (Array.to_slice CATALOG)).val = 8 := by simp

/-- A run of the loop of `catalog_rows` from catalog entry `i` with the
codes `rows` so far, answering `r`. -/
inductive CatalogRowsRun (defaults : Slice U8) (host : HostContext) :
    Codes → Usize → Codes → Prop
  /-- Past the last catalog entry: the codes so far. -/
  | done {rows : Codes} {i : Usize} (stop : ¬ i < Slice.len (Array.to_slice CATALOG)) :
      CatalogRowsRun defaults host rows i rows
  /-- A default row holds the code: nothing added. -/
  | configured {rows r : Codes} {i i₁ row : Usize} {code : U8}
      (more : i < Slice.len (Array.to_slice CATALOG)) (entry : Array.index_usize CATALOG i = ok code)
      (find : fallback_row defaults code = ok row) (held : ¬ row ≥ Slice.len defaults)
      (next : i + 1#usize = ok i₁) (rest : CatalogRowsRun defaults host rows i₁ r) :
      CatalogRowsRun defaults host rows i r
  /-- No default row and no client default: nothing added. -/
  | noDefault {rows r : Codes} {i i₁ row : Usize} {code : U8}
      (more : i < Slice.len (Array.to_slice CATALOG)) (entry : Array.index_usize CATALOG i = ok code)
      (find : fallback_row defaults code = ok row) (past : row ≥ Slice.len defaults)
      (dflt : client_default host code = ok none)
      (next : i + 1#usize = ok i₁) (rest : CatalogRowsRun defaults host rows i₁ r) :
      CatalogRowsRun defaults host rows i r
  /-- No default row but a client default: the code added. -/
  | defaulted {rows rows₁ r : Codes} {i i₁ row : Usize} {code : U8} {v : Value}
      (more : i < Slice.len (Array.to_slice CATALOG)) (entry : Array.index_usize CATALOG i = ok code)
      (find : fallback_row defaults code = ok row) (past : row ≥ Slice.len defaults)
      (dflt : client_default host code = ok (some v)) (add : Codes.add rows code = ok rows₁)
      (next : i + 1#usize = ok i₁) (rest : CatalogRowsRun defaults host rows₁ i₁ r) :
      CatalogRowsRun defaults host rows i r

/-- The catalog as a slice. -/
theorem catalog_lift : lift (Array.to_slice CATALOG) = ok (Array.to_slice CATALOG) := rfl

private theorem loop_to_run (defaults : Slice U8) (host : HostContext) :
    ∀ (n : Nat) (rows : Codes) (i : Usize) (r : Codes), 8 - i.val = n →
    catalog_rows_loop defaults host rows i = ok r → CatalogRowsRun defaults host rows i r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rows i r hn h
    rw [catalog_rows_loop, catalog_lift, bind_ok] at h
    by_cases hlt : i < Slice.len (Array.to_slice CATALOG)
    · have hilt : i.val < 8 := by
        have := (UScalar.lt_equiv _ _).1 hlt; have := catalog_slice_len; omega
      rw [ite_eq_left hlt] at h
      obtain ⟨code, he, h⟩ := bind_eq_ok.mp h
      obtain ⟨row, hrow, h⟩ := bind_eq_ok.mp h
      obtain ⟨rows₁, hr1, h⟩ := bind_eq_ok.mp h
      obtain ⟨i₁, hi, h⟩ := bind_eq_ok.mp h
      have hv := add_val hi
      have h1 : (1#usize).val = 1 := rfl
      have hrest := ih _ (by omega) _ _ _ rfl h
      by_cases hge : row ≥ Slice.len defaults
      · rw [ite_eq_left hge] at hr1
        obtain ⟨o, ho, hr1⟩ := bind_eq_ok.mp hr1
        cases o with
        | none =>
          obtain rfl := ok_inj hr1
          exact .noDefault hlt he hrow hge ho hi hrest
        | some v => exact .defaulted hlt he hrow hge ho hr1 hi hrest
      · rw [ite_eq_right hge] at hr1
        obtain rfl := ok_inj hr1
        exact .configured hlt he hrow hge hi hrest
    · rw [ite_eq_right hlt] at h
      rw [← ok_inj h]
      exact .done hlt

private theorem loop_of_run {defaults : Slice U8} {host : HostContext} {rows : Codes}
    {i : Usize} {r : Codes} (run : CatalogRowsRun defaults host rows i r) :
    catalog_rows_loop defaults host rows i = ok r := by
  induction run with
  | done hs => rw [catalog_rows_loop, catalog_lift, bind_ok, ite_eq_right hs]
  | configured hm he hrow hge hi _ ih =>
    rw [catalog_rows_loop, catalog_lift, bind_ok, ite_eq_left hm, he, bind_ok, hrow, bind_ok]
    dsimp only
    rw [ite_eq_right hge, bind_ok, hi, bind_ok, ih]
  | noDefault hm he hrow hge ho hi _ ih =>
    rw [catalog_rows_loop, catalog_lift, bind_ok, ite_eq_left hm, he, bind_ok, hrow, bind_ok]
    dsimp only
    rw [ite_eq_left hge, ho, bind_ok]
    simp only [bind_ok, hi, ih]
  | defaulted hm he hrow hge ho ha hi _ ih =>
    rw [catalog_rows_loop, catalog_lift, bind_ok, ite_eq_left hm, he, bind_ok, hrow, bind_ok]
    dsimp only
    rw [ite_eq_left hge, ho, bind_ok]
    simp only [ha, bind_ok, hi, ih]

/-- The effect lemma of the loop of `catalog_rows`. -/
theorem catalog_rows_loop_effect (defaults : Slice U8) (host : HostContext)
    (rows : Codes) (i : Usize) (r : Codes) :
    catalog_rows_loop defaults host rows i = ok r ↔ CatalogRowsRun defaults host rows i r :=
  ⟨loop_to_run defaults host _ rows i r rfl, loop_of_run⟩

/-- The catalog scan returns whether a default is supplied or computed. -/
theorem catalog_rows_loop_ok (defaults : Slice U8) (h : HostContext) :
    ∀ k (rows : Codes) (i : Usize), 8 - i.val = k →
      ∃ r, catalog_rows_loop defaults h rows i = ok r := by
  intro k
  induction k with
  | zero =>
    intro rows i hk
    have hc : ¬ (i < Slice.len (Array.to_slice CATALOG)) := by
      have := catalog_slice_len; scalar_tac
    exact ⟨rows, (catalog_rows_loop_effect defaults h rows i rows).mpr (.done hc)⟩
  | succ k ih =>
    intro rows i hk
    have hc : i < Slice.len (Array.to_slice CATALOG) := by
      have := catalog_slice_len; scalar_tac
    have hidx : Array.index_usize CATALOG i ⦃ fun _ => True ⦄ := by
      step*
    obtain ⟨code, hcode, -⟩ := ok_of_spec hidx
    obtain ⟨row, hrow⟩ := fallback_row_returns defaults code
    obtain ⟨o, ho⟩ := client_default_ok h code
    have hi1 : (i + 1#usize : Result Usize) ⦃ fun j => j.val = i.val + 1 ⦄ := by
      step*
    obtain ⟨j, hj, hjv⟩ := ok_of_spec hi1
    have hk' : 8 - j.val = k := by have := catalog_slice_len; scalar_tac
    by_cases hge : row ≥ Slice.len defaults
    case neg =>
      obtain ⟨r, hr⟩ := ih rows j hk'
      exact ⟨r, (catalog_rows_loop_effect defaults h rows i r).mpr
        (.configured hc hcode hrow hge hj ((catalog_rows_loop_effect defaults h rows j r).mp hr))⟩
    cases o with
    | none =>
      obtain ⟨r, hr⟩ := ih rows j hk'
      exact ⟨r, (catalog_rows_loop_effect defaults h rows i r).mpr
        (.noDefault hc hcode hrow hge ho hj ((catalog_rows_loop_effect defaults h rows j r).mp hr))⟩
    | some v =>
      obtain ⟨rows1, hr1⟩ := codes_add_ok rows code
      obtain ⟨r, hr⟩ := ih rows1 j hk'
      exact ⟨r, (catalog_rows_loop_effect defaults h rows i r).mpr
        (.defaulted hc hcode hrow hge ho hr1 hj ((catalog_rows_loop_effect defaults h rows1 j r).mp hr))⟩

end DhcpEffect
