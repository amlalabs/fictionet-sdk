module

public import FictionetLayerTcp.Groups.conn_MIN_R2_SYN_MS
import all FictionetLayerTcp.Groups.conn_MIN_R2_SYN_MS

/-! # `RetransLimits::DEFAULT`, the one place proofs read it

Default RFC 9293 section 3.8.3 limits.

`DEFAULT_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.RetransLimits.DEFAULT`; every other proof rewrites
with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `RetransLimits::DEFAULT`. -/
theorem conn.RetransLimits.DEFAULT_eq
   :
  conn.RetransLimits.DEFAULT = (
  {
    r2_syn_ms := conn.MIN_R2_SYN_MS,
    una_since := 0#u64,
    retry_since := 0#u64,
    probe_since := seq.FAR,
    retransmissions := 0#u8,
    first_handoff := conn.FirstHandoff.None,
    r1_advised := false,
    probe_seen := false,
    probe_ms := 0#u64,
    probe_owed := conn.Probe.No,
    negative_advice_owed := false
  }) := by
  unfold conn.RetransLimits.DEFAULT; rfl

end fictionet_layer_tcp

end
