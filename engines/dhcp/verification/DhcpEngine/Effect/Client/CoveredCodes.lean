import FictionetEngineDhcp.Groups.cover
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.covered_codes_loop0

/-! # `covered_codes` and its two loops, the one place proofs read them

Form: Run + iff (`Loop0Run`, `Loop1Run`, `CoveredCodesRun`, `loop0_effect`, `loop1_effect`, `covered_codes_effect`).

`covered_codes` covers (`cover`) first every parameter the client lists
explicitly (`Loop0Run`), then every catalog code the host requires
(`Codes.has`, `Loop1Run`), starting from no codes. `covered_codes_effect`
states a run as `CoveredCodesRun`; `loop0_effect` and `loop1_effect` state
the loops' runs. These are the only proofs that unfold `covered_codes`,
`covered_codes_loop0` and `covered_codes_loop1`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B : Type _} (asRef : core.convert.AsRef B (Slice U8))

/-- A run of the loop over the explicit parameters, from index `i`. -/
inductive Loop0Run (explicit : Slice Parameter) (idx : dhcp.Index) (m : Received B)
    (vendor : Bool) : Slice U8 → Codes → Usize → Slice U8 × Codes → Prop
  | done {sc : Slice U8} {covered : Codes} {i : Usize} (stop : ¬ i < Slice.len explicit) :
      Loop0Run explicit idx m vendor sc covered i (sc, covered)
  | step {sc sc₁ : Slice U8} {covered covered₁ : Codes} {i i₁ : Usize} {p : Parameter}
      {r : Slice U8 × Codes}
      (more : i < Slice.len explicit) (param : Slice.index_usize explicit i = ok p)
      (covers : cover asRef covered idx sc m vendor p.code = ok (covered₁, sc₁))
      (next : i + 1#usize = ok i₁) (rest : Loop0Run explicit idx m vendor sc₁ covered₁ i₁ r) :
      Loop0Run explicit idx m vendor sc covered i r

/-- A run of the loop over the catalog codes, from index `j`. -/
inductive Loop1Run (host : Codes) (idx : dhcp.Index) (m : Received B) (vendor : Bool) :
    Slice U8 → Codes → Usize → Codes × Slice U8 → Prop
  | done {sc : Slice U8} {covered : Codes} {j : Usize}
      (stop : ¬ j < Slice.len (Array.to_slice CATALOG)) :
      Loop1Run host idx m vendor sc covered j (covered, sc)
  | covering {sc sc₁ : Slice U8} {covered covered₁ : Codes} {j j₁ : Usize} {code : U8}
      {r : Codes × Slice U8}
      (more : j < Slice.len (Array.to_slice CATALOG))
      (entry : Array.index_usize CATALOG j = ok code) (wanted : Codes.has host code = ok true)
      (covers : cover asRef covered idx sc m vendor code = ok (covered₁, sc₁))
      (next : j + 1#usize = ok j₁) (rest : Loop1Run host idx m vendor sc₁ covered₁ j₁ r) :
      Loop1Run host idx m vendor sc covered j r
  | skipping {sc : Slice U8} {covered : Codes} {j j₁ : Usize} {code : U8}
      {r : Codes × Slice U8}
      (more : j < Slice.len (Array.to_slice CATALOG))
      (entry : Array.index_usize CATALOG j = ok code) (wanted : Codes.has host code = ok false)
      (next : j + 1#usize = ok j₁) (rest : Loop1Run host idx m vendor sc covered j₁ r) :
      Loop1Run host idx m vendor sc covered j r

/-- A run of `covered_codes`. -/
inductive CoveredCodesRun (explicit : Slice Parameter) (host : Codes) (idx : dhcp.Index)
    (sc : Slice U8) (m : Received B) (vendor : Bool) : Codes × Slice U8 → Prop
  | run {sc₁ : Slice U8} {covered : Codes} {r : Codes × Slice U8}
      (first : Loop0Run asRef explicit idx m vendor sc Codes.NONE 0#usize (sc₁, covered))
      (second : Loop1Run asRef host idx m vendor sc₁ covered 0#usize r) :
      CoveredCodesRun explicit host idx sc m vendor r

section
variable (explicit : Slice Parameter) (host : Codes) (idx : dhcp.Index) (m : Received B)
  (vendor : Bool)

private theorem loop0_to_run : ∀ (n : Nat) (sc : Slice U8) (covered : Codes) (i : Usize)
    (r : Slice U8 × Codes), explicit.val.length - i.val = n →
    covered_codes_loop0 asRef explicit idx sc m vendor covered i = ok r →
    Loop0Run asRef explicit idx m vendor sc covered i r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro sc covered i r hn h
    rw [covered_codes_loop0] at h
    by_cases hlt : i < Slice.len explicit
    · have hilt : i.val < explicit.val.length := by
        have := (UScalar.lt_equiv _ _).1 hlt; simpa using this
      simp only [hlt, ↓reduceIte] at h
      obtain ⟨p, hp, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨covered₁, sc₁⟩, hc, h⟩ := bind_eq_ok.mp h
      obtain ⟨i₁, hi, h⟩ := bind_eq_ok.mp h
      have hv := add_val hi
      have h1 : (1#usize).val = 1 := rfl
      exact .step hlt hp hc hi (ih _ (by omega) _ _ _ _ rfl h)
    · simp only [hlt, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .done hlt

private theorem loop0_of_run {sc : Slice U8} {covered : Codes} {i : Usize}
    {r : Slice U8 × Codes} (run : Loop0Run asRef explicit idx m vendor sc covered i r) :
    covered_codes_loop0 asRef explicit idx sc m vendor covered i = ok r := by
  induction run with
  | done hs =>
    rw [covered_codes_loop0]
    simp only [hs, ↓reduceIte]
  | step hm hp hc hi _ ih =>
    rw [covered_codes_loop0]
    simp only [hm, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨_, hp, bind_eq_ok.mpr ⟨_, hc, bind_eq_ok.mpr ⟨_, hi, ih⟩⟩⟩

/-- The effect lemma of the loop over the explicit parameters. -/
theorem loop0_effect (sc : Slice U8) (covered : Codes) (i : Usize) (r : Slice U8 × Codes) :
    covered_codes_loop0 asRef explicit idx sc m vendor covered i = ok r ↔
      Loop0Run asRef explicit idx m vendor sc covered i r :=
  ⟨loop0_to_run asRef explicit idx m vendor _ sc covered i r rfl,
    loop0_of_run asRef explicit idx m vendor⟩

private theorem catalog_slice {s : Slice U8} (h : lift (Array.to_slice CATALOG) = ok s) :
    s = Array.to_slice CATALOG := by
  simp only [lift, Result.ok.injEq] at h
  exact h.symm

private theorem loop1_to_run : ∀ (n : Nat) (sc : Slice U8) (covered : Codes) (j : Usize)
    (r : Codes × Slice U8), CATALOG.val.length - j.val = n →
    covered_codes_loop1 asRef host idx sc m vendor covered j = ok r →
    Loop1Run asRef host idx m vendor sc covered j r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro sc covered j r hn h
    rw [covered_codes_loop1] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
    obtain rfl := catalog_slice hs
    by_cases hlt : j < Slice.len (Array.to_slice CATALOG)
    · have hjlt : j.val < CATALOG.val.length := by
        have := (UScalar.lt_equiv _ _).1 hlt; simpa [Array.to_slice] using this
      simp only [hlt, ↓reduceIte] at h
      obtain ⟨code, he, h⟩ := bind_eq_ok.mp h
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨sc₁, covered₁⟩, hcv, h⟩ := bind_eq_ok.mp h
      obtain ⟨j₁, hj, h⟩ := bind_eq_ok.mp h
      have hv := add_val hj
      have h1 : (1#usize).val = 1 := rfl
      have hrest := ih _ (by omega) _ _ _ _ rfl h
      cases b with
      | true =>
        obtain ⟨⟨covered₂, sc₂⟩, hc, hcv⟩ := bind_eq_ok.mp hcv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcv)
        exact .covering hlt he hb hc hj hrest
      | false =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcv)
        exact .skipping hlt he hb hj hrest
    · simp only [hlt, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .done hlt

private theorem loop1_of_run {sc : Slice U8} {covered : Codes} {j : Usize}
    {r : Codes × Slice U8} (run : Loop1Run asRef host idx m vendor sc covered j r) :
    covered_codes_loop1 asRef host idx sc m vendor covered j = ok r := by
  induction run with
  | done hs =>
    rw [covered_codes_loop1]
    refine bind_eq_ok.mpr ⟨_, rfl, ?_⟩
    simp only [hs, ↓reduceIte]
  | covering hm he hb hc hj _ ih =>
    rw [covered_codes_loop1]
    refine bind_eq_ok.mpr ⟨_, rfl, ?_⟩
    simp only [hm, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨_, he, bind_eq_ok.mpr ⟨_, hb, bind_eq_ok.mpr ⟨_,
      bind_eq_ok.mpr ⟨_, hc, rfl⟩, bind_eq_ok.mpr ⟨_, hj, ih⟩⟩⟩⟩
  | skipping hm he hb hj _ ih =>
    rw [covered_codes_loop1]
    refine bind_eq_ok.mpr ⟨_, rfl, ?_⟩
    simp only [hm, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨_, he, bind_eq_ok.mpr ⟨_, hb, bind_eq_ok.mpr ⟨_, rfl,
      bind_eq_ok.mpr ⟨_, hj, ih⟩⟩⟩⟩

/-- The effect lemma of the loop over the catalog codes. -/
theorem loop1_effect (sc : Slice U8) (covered : Codes) (j : Usize) (r : Codes × Slice U8) :
    covered_codes_loop1 asRef host idx sc m vendor covered j = ok r ↔
      Loop1Run asRef host idx m vendor sc covered j r :=
  ⟨loop1_to_run asRef host idx m vendor _ sc covered j r rfl,
    loop1_of_run asRef host idx m vendor⟩

end

/-- The effect lemma of `covered_codes`. -/
theorem covered_codes_effect (explicit : Slice Parameter) (host : Codes) (idx : dhcp.Index)
    (sc : Slice U8) (m : Received B) (vendor : Bool) (r : Codes × Slice U8) :
    covered_codes asRef explicit host idx sc m vendor = ok r ↔
      CoveredCodesRun asRef explicit host idx sc m vendor r := by
  unfold covered_codes
  constructor
  · intro h
    obtain ⟨⟨sc₁, covered⟩, h0, h⟩ := bind_eq_ok.mp h
    exact .run ((loop0_effect asRef explicit idx m vendor _ _ _ _).mp h0)
      ((loop1_effect asRef host idx m vendor _ _ _ _).mp h)
  · intro run
    cases run with
    | run h0 h1 =>
      exact bind_eq_ok.mpr ⟨_, (loop0_effect asRef explicit idx m vendor _ _ _ _).mpr h0,
        (loop1_effect asRef host idx m vendor _ _ _ _).mpr h1⟩

end DhcpEffect
