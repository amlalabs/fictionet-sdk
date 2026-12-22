import FictionetEngineDhcp.Groups.values_configuration_code
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.configuration_codes_loop

/-! # `configuration_codes`, the one place proofs read it

Form: Run + iff (`ConfigurationCodesRun`, `configuration_codes_loop_effect`,
`configuration_codes_effect`).

Whether every default row names a code the client may configure: the loop
reads each row's code through `values::configuration_code` and keeps the
conjunction. `configuration_codes_loop_effect` states the loop's run;
`configuration_codes_effect` states the call as the run from the first row
with nothing refused yet. These are the only proofs that unfold
`configuration_codes` and its loop; `configuration_codes_of_empty` (no rows
pass) is read from them. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- A run of the loop of `configuration_codes` from row `i`, with `all` so
far, answering `r`. -/
inductive ConfigurationCodesRun (ps : Slice Parameter) : Bool → Usize → Bool → Prop
  /-- Past the last row: the conjunction so far. -/
  | done {all : Bool} {i : Usize} (stop : ¬ i < Slice.len ps) :
      ConfigurationCodesRun ps all i all
  /-- Row `i`: its code read, the rest from the next row. -/
  | step {all b r : Bool} {i i₁ : Usize} {p : Parameter} (more : i < Slice.len ps)
      (row : Slice.index_usize ps i = ok p)
      (configurable : values.configuration_code p.code = ok b)
      (next : i + 1#usize = ok i₁) (rest : ConfigurationCodesRun ps (all && b) i₁ r) :
      ConfigurationCodesRun ps all i r

private theorem loop_to_run (ps : Slice Parameter) : ∀ (n : Nat) (all : Bool) (i : Usize)
    (r : Bool), ps.val.length - i.val = n →
    configuration_codes_loop ps all i = ok r → ConfigurationCodesRun ps all i r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro all i r hn h
    rw [configuration_codes_loop] at h
    by_cases hlt : i < Slice.len ps
    · have hilt : i.val < ps.val.length := by
        have := (UScalar.lt_equiv _ _).1 hlt; simpa using this
      simp only [hlt, ↓reduceIte] at h
      obtain ⟨p, hp, h⟩ := bind_eq_ok.mp h
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      obtain ⟨i₁, hi, h⟩ := bind_eq_ok.mp h
      have hv := add_val hi
      have h1 : (1#usize).val = 1 := rfl
      exact .step hlt hp hb hi (ih _ (by omega) _ _ _ rfl h)
    · simp only [hlt, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .done hlt

private theorem loop_of_run {ps : Slice Parameter} {all : Bool} {i : Usize} {r : Bool}
    (run : ConfigurationCodesRun ps all i r) : configuration_codes_loop ps all i = ok r := by
  induction run with
  | done hs =>
    rw [configuration_codes_loop]
    simp only [hs, ↓reduceIte]
  | step hm hp hb hi _ ih =>
    rw [configuration_codes_loop]
    simp only [hm, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨_, hp, bind_eq_ok.mpr ⟨_, hb, bind_eq_ok.mpr ⟨_, hi, ih⟩⟩⟩

/-- The effect lemma of the loop of `configuration_codes`. -/
theorem configuration_codes_loop_effect (ps : Slice Parameter) (all : Bool) (i : Usize)
    (r : Bool) :
    configuration_codes_loop ps all i = ok r ↔ ConfigurationCodesRun ps all i r :=
  ⟨loop_to_run ps _ all i r rfl, loop_of_run⟩

/-- The effect lemma of `configuration_codes`. -/
theorem configuration_codes_effect (ps : Slice Parameter) (r : Bool) :
    configuration_codes ps = ok r ↔ ConfigurationCodesRun ps true 0#usize r :=
  configuration_codes_loop_effect ps true 0#usize r

/-- No default rows pass the check. -/
theorem configuration_codes_of_empty (ps : Slice Parameter) (hlen : Slice.len ps = 0#usize) :
    configuration_codes ps = ok true :=
  (configuration_codes_effect ps true).mpr (.done (by simp [hlen]))

end DhcpEffect
