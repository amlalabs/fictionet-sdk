module

public import FictionetLayerTcp.Groups.conn_Incarnation_flight_beyond_probe
import all FictionetLayerTcp.Groups.conn_Incarnation_flight_beyond_probe

/-! # `Incarnation::flight_beyond_probe`, the one place proofs read it

Whether more than a persist probe's octet is in flight: anything outstanding
beyond the one octet at SND.UNA first sent as a probe.

`flight_beyond_probe_eq` states what the translation computes, exactly. It
is the only proof that unfolds `conn.Incarnation.flight_beyond_probe`; every
other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Incarnation::flight_beyond_probe`. -/
theorem conn.Incarnation.flight_beyond_probe_eq
  (self : conn.Incarnation) :
  conn.Incarnation.flight_beyond_probe self = (do
  let probe ←
    if self.retrans.probe_at = self.send.una
    then ok 1#u64
    else ok 0#u64
  let i ← seq.sub0 self.send.max self.send.una
  ok (i > probe)) := by
  unfold conn.Incarnation.flight_beyond_probe; rfl

end fictionet_layer_tcp

end
