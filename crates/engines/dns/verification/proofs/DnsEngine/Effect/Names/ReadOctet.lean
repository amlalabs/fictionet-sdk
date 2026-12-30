import DnsEngine.Effect.Names.IsDigit

/-! # `names::read_octet`, the one place proofs read it

`read_octet` reads the octet a text spells at `at` and says where the text
goes on. It always returns, and the text goes on past `at`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Names

@[step] theorem read_octet_spec (text : Slice U8) (at_ : Usize) (inside : at_.val < text.length) :
    names.read_octet text at_ ⦃ r => ∀ p, r = .Ok p → at_.val < p.2.val ⦄ := by
  unfold names.read_octet
  step*

end DnsEffect.Names
