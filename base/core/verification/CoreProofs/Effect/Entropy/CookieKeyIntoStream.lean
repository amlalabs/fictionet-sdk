module

public import FictionetCore.Groups.entropy_CookieKey
public import Entropy

@[expose] public section

/-! # `CookieKey::into_stream`, the one place proofs read it

`CookieKey::into_stream` starts the ChaCha20 stream seeded with the key's 32
octets (`Stream::new`), as every other entropy source does.

`cookie_key_into_stream_eq` states the call as `Stream::new` on the seed;
`cookie_key_into_stream_spec` states what that answers: a well-formed stream
(`EntropyProofs.Inv`) that stands for the spec's stream at the seed's start.
They are the only proofs that unfold `entropy.CookieKey.into_stream`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Entropy

/-- The effect lemma of `CookieKey::into_stream`: `Stream::new` on the seed. -/
theorem cookie_key_into_stream_eq (key : entropy.CookieKey) :
    entropy.CookieKey.into_stream key = entropy.StreamChaCha20.new key.seed := by
  unfold entropy.CookieKey.into_stream; rfl

/-- The stream `into_stream` answers: well formed, at the start of the spec's
ChaCha20 stream for the seed. -/
theorem cookie_key_into_stream_spec (key : entropy.CookieKey) :
    ∃ stream, entropy.CookieKey.into_stream key = ok stream ∧
      EntropyProofs.Inv EntropySpec.Generator.chacha20 () stream ∧
      EntropyProofs.view stream = EntropySpec.Stream.new (EntropyProofs.seedOf key.seed) := by
  obtain ⟨stream, run, inv, view⟩ := EntropyProofs.with_generator_spec _
    EntropySpec.Generator.chacha20 () EntropyProofs.chacha20_computes key.seed
  exact ⟨stream, by rw [cookie_key_into_stream_eq, EntropyProofs.new_spec]; exact run, inv, view⟩

end CoreEffect.Entropy
