import FictionetLayerTcp.Groups.syn_source_unspecified
import FictionetLayerTcp.Groups.syn_ignored_at

/-! # `syn_ignored_at`, the one place proofs read it

`syn_ignored` of a SYN. Out of line: a SYN is rare, and the test on every
other segment stays one instruction where it is made.

`syn_ignored_at_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.syn_ignored_at`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `syn_ignored_at` as the translation writes it. -/
theorem syn_ignored_at_eq
    (syns : Syns) (network : fictionet_proto_tcp.segment.Network) :
    fictionet_layer_tcp.syn_ignored_at syns network =
      ((do
      let b ← match syns with
                | Syns.Taken => ok false
                | Syns.Ignored => ok true
      if b
      then ok true
      else
        let (source, destination) ← addresses_of network
        let b1 ← syn_source_unspecified network
        let b2 ← fictionet_core.endpoints.Address.is_group source
        let b3 ← fictionet_core.endpoints.Address.is_group destination
        ok ((b1 || b2) || b3)
      ) : Result Bool) := rfl

end TcpEffect
