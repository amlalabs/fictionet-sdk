import FictionetLayerTcp.Groups.listening_network

/-! # `listening_network`, the one place proofs read it

The network of a listener opened on `bound`: its local address, or the
unspecified one, and an unspecified remote address of the same family.
It is the only file that unfolds `fictionet_layer_tcp.listening_network`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The addresses of a listener opened on `bound`. -/
def listeningNetwork : conn.Bound → fictionet_proto_tcp.segment.Network
  | .Any => .V4 0#u32 0#u32
  | .V4 here => .V4 here 0#u32
  | .V6 here => .V6 here 0#u128

theorem listening_network_run (bound : conn.Bound) :
    listening_network bound = ok (listeningNetwork bound) := by
  cases bound <;> rfl

end TcpEffect
