module

public import FictionetCore.Groups.entropy_CookieKey

@[expose] public section

/-! # `CookieKey::new`, the one place proofs read it

`CookieKey::new` keeps the 32 seed octets the caller passes in as the key of a
host's SYN cookies. Nothing is drawn or derived: the caller supplies the
randomness.

`cookie_key_new_eq` states the call. It is the only proof that unfolds
`entropy.CookieKey.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Entropy

/-- The effect lemma of `CookieKey::new`: the key holds the seed. -/
theorem cookie_key_new_eq (seed : Std.Array U8 32#usize) :
    entropy.CookieKey.new seed = ok { seed } := by
  unfold entropy.CookieKey.new; rfl

end CoreEffect.Entropy
