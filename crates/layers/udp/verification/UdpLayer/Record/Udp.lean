import FictionetLayerUdp.Groups.memory_Config

/-! # The parts of the UDP layer's record

`Part` names each field of the translated `Udp` record (`crates/layers/udp/src/lib.rs`),
one constructor per field, and `Part.Same p s s'` says `s'` keeps part `p` of
`s`. A frame lemma over an invariant lists the parts each of its fields reads;
a step then names the parts it changes and proves only the fields that read
one of them. A new native field costs one constructor and one `Same` arm.

What the invariants read that is not in this record: `UdpLayerSim.Sim` also
reads the reading's state `q` (`Udp.Host.Run`), the answers handed up `ups`
(only through the receive port each handle names), the row count `n`, the
configuration `c`, and the memory `mem`. Its frame (`UdpLayer/Inv/Sim/Frame.lean`)
names the first three as `UdpLayerSim.Obs`, which a step lists when it moves
them, the way TCP's `rowMatchesInc_frame` lists its log observers beside the
row parts; `c` and `mem` are the same before and after every step.
-/

open Aeneas Aeneas.Std fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRecord

/-- The fields of the translated `Udp` record. -/
inductive Part where
  | rows | turn | chosen | source4 | source6 | addresses | size4Max | size6Max
  | sendError | sendErrorAt | ephemeralKey | ephemeralBinds | deferredAt | bootstrap
  deriving DecidableEq

/-- `s'` keeps part `p` of `s`. -/
def Part.Same {X M P R AD : Type} : Part → Udp X M P R AD → Udp X M P R AD → Prop
  | .rows, s, s' => s'.rows = s.rows
  | .turn, s, s' => s'.turn = s.turn
  | .chosen, s, s' => s'.chosen = s.chosen
  | .source4, s, s' => s'.source4 = s.source4
  | .source6, s, s' => s'.source6 = s.source6
  | .addresses, s, s' => s'.addresses = s.addresses
  | .size4Max, s, s' => s'.size4_max = s.size4_max
  | .size6Max, s, s' => s'.size6_max = s.size6_max
  | .sendError, s, s' => s'.send_error = s.send_error
  | .sendErrorAt, s, s' => s'.send_error_at = s.send_error_at
  | .ephemeralKey, s, s' => s'.ephemeral_key = s.ephemeral_key
  | .ephemeralBinds, s, s' => s'.ephemeral_binds = s.ephemeral_binds
  | .deferredAt, s, s' => s'.deferred_at = s.deferred_at
  | .bootstrap, s, s' => s'.bootstrap = s.bootstrap

/-- Every part is kept by a record and itself. -/
theorem Part.same_refl {X M P R AD : Type} (p : Part) (s : Udp X M P R AD) : p.Same s s := by
  cases p <;> rfl

/-- Keeping parts composes. -/
theorem Part.same_trans {X M P R AD : Type} (p : Part) {s1 s2 s3 : Udp X M P R AD}
    (h1 : p.Same s1 s2) (h2 : p.Same s2 s3) : p.Same s1 s3 := by
  cases p <;> exact h2.trans h1

end UdpLayerRecord
