module

public import FictionetCore.Groups.entropy_Ipv4IdKey
public import FictionetCore.Groups.entropy_Ipv4IdKey_into_key
import all FictionetCore.Groups.entropy_Ipv4IdKey_into_key

@[expose] public section

/-! # `Ipv4IdKey::into_key`, the one place proofs read it

`Ipv4IdKey::into_key` gives up the key's 32 seed octets, the key a host's
IPv4 Identifications are drawn with.

`ipv4_id_key_into_key_eq` states the call. It is the only proof that unfolds
`entropy.Ipv4IdKey.into_key`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Entropy

/-- The effect lemma of `Ipv4IdKey::into_key`: the seed, as it was given. -/
theorem ipv4_id_key_into_key_eq (key : entropy.Ipv4IdKey) :
    entropy.Ipv4IdKey.into_key key = ok key.seed := by
  unfold entropy.Ipv4IdKey.into_key; rfl

end CoreEffect.Entropy
