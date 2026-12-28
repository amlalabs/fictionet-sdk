import FictionetRouter.Groups.options_once_bit
import Library

/-! # Uniqueness mask bit for IPv4 options

`options.once_bit` returns a bitmask value on every option type byte. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

theorem once_bit_spec (kind : U8) :
    options.once_bit kind ⦃ b =>
      b = (if kind = 7#u8 then 1#u8
           else if kind = 68#u8 then 2#u8
           else if kind = 131#u8 ∨ kind = 137#u8 then 4#u8
           else 0#u8) ⦄ := by
  unfold options.once_bit
  split
  · simp only [WP.spec_ok]; decide
  · simp only [WP.spec_ok]; decide
  · simp only [WP.spec_ok]; decide
  · simp only [WP.spec_ok]; decide
  · rename_i h7 h68 h131 h137
    have hn7 : kind ≠ 7#u8 := fun h => by subst h; exact h7 (by decide)
    have hn68 : kind ≠ 68#u8 := fun h => by subst h; exact h68 (by decide)
    have hn131 : kind ≠ 131#u8 := fun h => by subst h; exact h131 (by decide)
    have hn137 : kind ≠ 137#u8 := fun h => by subst h; exact h137 (by decide)
    simp only [WP.spec_ok, hn7, hn68, hn131, hn137, or_self, ↓reduceIte]

theorem once_bit_total (kind : U8) :
    ∃ b, options.once_bit kind = ok b :=
  let ⟨b, hb, _⟩ := Library.ok_of_spec (once_bit_spec kind)
  ⟨b, hb⟩

end RouterProofs.Effect.Options
