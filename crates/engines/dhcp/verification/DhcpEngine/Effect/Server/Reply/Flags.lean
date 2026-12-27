import DhcpEngine.Lemmas.Server.Reply.Answer
import DhcpEngine.Lemmas.Server.Lib

/-! # `reply::flags`, the one place proofs read it

`flags request answer`: the BROADCAST bit of a reply, set for a DHCPNAK
through a relay and when the request set it (`Request::broadcast`).

Form: straight-line (one outcome). `flags_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerReply

open DhcpServerEncode

/-- The effect lemma of `reply::flags`, through `Request::broadcast`'s answer. -/
theorem flags_eq (r : server.request.Request) (a : server.reply.Answer) (b : Bool)
    (hb : server.request.Request.broadcast r = ok b) :
    server.reply.flags r a =
      ok (if (isNak a && r.header.giaddr != 0#u32) || b then 32768#u16 else 0#u16) := by
  unfold server.reply.flags
  generalize (r.header.giaddr != 0#u32) = g
  cases a <;> simp only [bind_ok, hb] <;> cases g <;> cases b <;> rfl

end DhcpServerReply
