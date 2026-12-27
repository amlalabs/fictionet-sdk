import DhcpEngine.Lemmas.Server.Reply.Answer

/-! # `reply::ciaddr`, the one place proofs read it

`ciaddr request answer`: the request's 'ciaddr' in a DHCPACK, else zero.

Form: straight-line (one outcome). `ciaddr_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerReply

open DhcpServerEncode

/-- The effect lemma of `reply::ciaddr`. -/
theorem ciaddr_eq (r : server.request.Request) (a : server.reply.Answer) :
    server.reply.ciaddr r a = ok (if isAck a then r.header.ciaddr else 0#u32) := by
  unfold server.reply.ciaddr
  cases a <;> rfl

end DhcpServerReply
