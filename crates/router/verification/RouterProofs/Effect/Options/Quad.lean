import FictionetRouter.Groups.options_quad
import Library

/-! # Reading four octets from a slice

`options.quad` reads four consecutive octets when four octets remain at `at`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

theorem quad_spec (p : Slice U8) (j : Usize) (h : j.val + 4 ≤ p.length) :
    options.quad p j ⦃ a =>
      a.val = [p.val[j.val]!, p.val[j.val + 1]!, p.val[j.val + 2]!, p.val[j.val + 3]!] ⦄ := by
  have hmax : p.length ≤ Usize.max := p.property
  have h0 : j.val < p.val.length := by scalar_tac
  have h1 : j.val + 1 < p.val.length := by scalar_tac
  have h2 : j.val + 2 < p.val.length := by scalar_tac
  have h3 : j.val + 3 < p.val.length := by scalar_tac
  unfold options.quad
  step as ⟨b0, hb0⟩
  step as ⟨j1, hj1⟩
  step as ⟨b1, hb1⟩
  step as ⟨j2, hj2⟩
  step as ⟨b2, hb2⟩
  step as ⟨j3, hj3⟩
  step as ⟨b3, hb3⟩
  simp only [Array.make, Array.from_val, hb0, hb1, hb2, hb3, hj1, hj2, hj3,
    getElem!_pos p.val j.val h0, getElem!_pos p.val (j.val + 1) h1,
    getElem!_pos p.val (j.val + 2) h2, getElem!_pos p.val (j.val + 3) h3]

theorem quad_total (p : Slice U8) (j : Usize) (h : j.val + 4 ≤ p.length) :
    ∃ a, options.quad p j = ok a :=
  let ⟨a, ha, _⟩ := Library.ok_of_spec (quad_spec p j h)
  ⟨a, ha⟩

end RouterProofs.Effect.Options
