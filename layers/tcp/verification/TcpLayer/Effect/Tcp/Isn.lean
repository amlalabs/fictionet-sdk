import FictionetLayerTcp.Groups.ISS_PER_MS

/-! # `isn`, the one place proofs read it

The ISN of the connection with `ends` sending its first SYN at `now`. "ISN =
M + F(localip, localport, remoteip, remoteport, secretkey)" (RFC 6528
section 3, RFC 9293 section 3.4.1, MUST-8 and MUST-9), in milliseconds: M is
the clock that ticks every 4 microseconds, taken modulo 2^32; `F()` is the
keyed pseudorandom function of `key` (core's `isn_hash`).

`isn_eq` states the call as the translation writes it. It is the only proof
that unfolds `fictionet_layer_tcp.isn`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `isn` as the translation writes it. -/
theorem isn_eq
    (key : Array Std.U8 32#usize) (ends : conn.Ends) (now : Std.U64) :
    fictionet_layer_tcp.isn key ends now =
      ((do
      let («local», remote) ← addresses_of ends.network
      let offset ←
        fictionet_core.endpoints.isn_hash key «local» ends.local_port remote
          ends.remote_port
      let i ← lift (UScalar.cast .U32 now)
      let i1 ← lift (core.num.U32.wrapping_mul i ISS_PER_MS)
      ok (core.num.U32.wrapping_add offset i1)
      ) : Result Std.U32) := rfl

end TcpEffect
