module

public import FictionetCore.Groups.entropy_CookieKey
public import FictionetCore.Groups.entropy_CookieKey_into_key
import all FictionetCore.Groups.entropy_CookieKey_into_key

@[expose] public section

/-! # `CookieKey::into_key`, the one place proofs read it

`CookieKey::into_key` gives up the key's 32 seed octets, the key a host's
cookie codec keeps.

`cookie_key_into_key_eq` states the call. It is the only proof that unfolds
`entropy.CookieKey.into_key`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Entropy

/-- The effect lemma of `CookieKey::into_key`: the seed, as it was given. -/
theorem cookie_key_into_key_eq (key : entropy.CookieKey) :
    entropy.CookieKey.into_key key = ok key.seed := by
  unfold entropy.CookieKey.into_key; rfl

end CoreEffect.Entropy
