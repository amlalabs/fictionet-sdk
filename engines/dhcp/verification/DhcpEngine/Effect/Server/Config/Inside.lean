import DhcpEngine.Lemmas.Server.Lib

/-! # `config::inside`, the one place proofs read it

`inside arena span`: the span lies in the arena.

Form: straight-line (one outcome). `inside_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::inside`. -/
theorem inside_eq (arena : Slice U8) (sp : server.config.Span) :
    server.config.inside arena sp =
      ok (decide (sp.start.val + sp.length.val ≤ arena.val.length)) := by
  unfold server.config.inside
  by_cases hle : sp.start > Slice.len arena
  · have hs : arena.val.length < sp.start.val := by
      have : (Slice.len arena).val < sp.start.val := hle
      simpa only [Slice.len_val, Slice.length] using this
    simp only [hle, ↓reduceIte, ok.injEq]
    symm
    rw [decide_eq_false_iff_not]
    omega
  · have hs : sp.start.val ≤ arena.val.length := by
      have : ¬ (Slice.len arena).val < sp.start.val := hle
      simp only [Slice.len_val, Slice.length] at this
      omega
    simp only [hle, ↓reduceIte]
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len arena)
      (y := sp.start) (by simp; omega))
    have hi2' : i2.val = arena.val.length - sp.start.val := by rw [hi2v.1]; simp
    rw [hi2, bind_ok, ok.injEq, decide_eq_decide, UScalar.le_equiv]
    constructor <;> intro <;> omega

end DhcpServerEffect
