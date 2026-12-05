import DhcpEngine.Lemmas.Server.Lib

/-! # `config::no_nul`, the one place proofs read it

`no_nul text`: no octet of the text is 0.

Form: straight-line (one outcome). `no_nul_eq` is its equation lemma;
`no_nul_true` reads it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::no_nul`. -/
theorem no_nul_eq (text : Slice U8) :
    server.config.no_nul text = ok (text.val.all fun x => x != 0#u8) := by
  have h := all_loop_eq text.val text.property (fun x => x != 0#u8)
    (server.config.no_nul_loop text)
    (by
      intro i z hi hz
      rw [server.config.no_nul_loop]
      simp only [(len_lt text i).2 hi, ↓reduceIte, index_ok text i hi, bind_ok, hz]
      by_cases h0 : text.val[i.val] = 0#u8 <;> simp [h0])
    (by
      intro i hi
      have hn : ¬ i < Slice.len text := fun h => by have := (len_lt text i).1 h; omega
      rw [server.config.no_nul_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, List.drop_zero] at h
  unfold server.config.no_nul
  exact h

/-- A text `no_nul` accepts has no octet 0. -/
theorem no_nul_true {text : Slice U8} (h : server.config.no_nul text = ok true) :
    ∀ x ∈ text.val, x ≠ 0#u8 := by
  rw [no_nul_eq, ok.injEq, List.all_eq_true] at h
  intro x hx
  simpa using h x hx

end DhcpServerEffect
