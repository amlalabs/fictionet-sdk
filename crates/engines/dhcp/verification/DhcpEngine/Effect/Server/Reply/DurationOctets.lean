import DhcpEngine.Effect.Server.Reply.WordOctets

/-! # `reply::duration_octets`, the one place proofs read it

`duration_octets d`: the four octets of a lease time or timer: its seconds
(`word_octets`), or 0xffffffff for infinity (RFC 2132 section 9.2).

Form: straight-line (one outcome). `duration_octets_eq` is its equation
lemma, with the answer `durationOctets d`. It is the only proof that unfolds
`reply::duration_octets`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerDraft

/-- What `duration_octets` answers. -/
def durationOctets : Duration → Array U8 4#usize
  | .Seconds n => wordOctets n
  | .Infinity => Array.repeat 4#usize 255#u8

/-- The effect lemma of `duration_octets`. -/
theorem duration_octets_eq (d : Duration) :
    server.reply.duration_octets d = ok (durationOctets d) := by
  unfold server.reply.duration_octets
  cases d with
  | Seconds n => exact word_octets_eq n
  | Infinity => rfl

end DhcpServerDraft
