import FictionetLayerTcp.Groups.ts_offset

/-! # `ts_offset`, the one place proofs read it

Per-connection timestamp clock offset (RFC 7323 section 7.1, RECOMMENDED).
Derived from `key` and the connection 4-tuple via a domain-separated
SipHash-2-4 input so it is independent of the ISN offset while preserving
RFC 6191 timestamp monotonicity across incarnations of the same 4-tuple.

`ts_offset_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.ts_offset`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `ts_offset` as the translation writes it. -/
theorem ts_offset_eq
    (key : Array Std.U8 32#usize) (ends : conn.Ends) :
    fictionet_layer_tcp.ts_offset key ends =
      ((do
      let («local», remote) ← addresses_of ends.network
      fictionet_core.endpoints.ts_offset_hash key «local» ends.local_port remote
        ends.remote_port
      ) : Result Std.U32) := rfl

end TcpEffect
