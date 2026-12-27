module

public import FictionetLayerTcp.Groups.conn_ChallengeLimit_DEFAULT
import all FictionetLayerTcp.Groups.conn_ChallengeLimit_DEFAULT

/-! # `ChallengeLimit::DEFAULT`, the one place proofs read it

Default challenge-ACK rate limit (100 per 1000 ms).

`DEFAULT_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.ChallengeLimit.DEFAULT`; every other proof rewrites
with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `ChallengeLimit::DEFAULT`. -/
theorem conn.ChallengeLimit.DEFAULT_eq
   :
  conn.ChallengeLimit.DEFAULT = (
  { window_ms := 0#u64, count := 0#u32 }) := by
  unfold conn.ChallengeLimit.DEFAULT; rfl

end fictionet_layer_tcp

end
