import DhcpEngine.Lemmas.Server.Reply.Answer

/-! # `reply::siaddr`, the one place proofs read it

`siaddr config answer`: the boot server, zero in a DHCPNAK.

Form: straight-line (one outcome). `siaddr_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerReply

open DhcpServerEncode

/-- The effect lemma of `reply::siaddr`. -/
theorem siaddr_eq (c : server.config.Config) (a : server.reply.Answer) :
    server.reply.siaddr c a = ok (if isNak a then 0#u32 else c.rules.boot_server) := by
  unfold server.reply.siaddr
  cases a <;> rfl

end DhcpServerReply
