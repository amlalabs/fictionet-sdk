module

public import FictionetLayerTcp.Groups.conn_Cc_DEFAULT
import all FictionetLayerTcp.Groups.conn_Cc_DEFAULT

/-! # `Cc::DEFAULT`, the one place proofs read it

Default congestion control state (RFC 5681 Reno).

`DEFAULT_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Cc.DEFAULT`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Cc::DEFAULT`. -/
theorem conn.Cc.DEFAULT_eq
   :
  conn.Cc.DEFAULT = ({ cubic := congestion.Cubic.INITIAL }) := by
  unfold conn.Cc.DEFAULT; rfl

end fictionet_layer_tcp

end
