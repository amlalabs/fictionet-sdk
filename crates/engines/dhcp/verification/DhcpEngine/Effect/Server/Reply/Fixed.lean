import DhcpEngine.Lemmas.Server.Lib

/-! # `reply::fixed`, the one place proofs read it

`fixed config request answer yiaddr`: the fixed fields of a reply (RFC 2131
Table 3) from the answers of `flags`, `ciaddr` and `siaddr`.

Form: straight-line (one outcome). `fixed_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerReply


/-- The effect lemma of `reply::fixed`, through the answers of `flags`,
`ciaddr` and `siaddr`. -/
theorem fixed_eq (c : server.config.Config) (r : server.request.Request)
    (a : server.reply.Answer) (y : U32) (f : U16) (ci si : U32)
    (hf : server.reply.flags r a = ok f) (hc : server.reply.ciaddr r a = ok ci)
    (hs : server.reply.siaddr c a = ok si) :
    ∃ fx, server.reply.fixed c r a y = ok fx ∧
      fx.header =
        { r.header with op := 2#u8, hops := 0#u8, secs := 0#u16, flags := f, ciaddr := ci,
                        yiaddr := y, siaddr := si } ∧
      fx.chaddr = r.chaddr ∧ fx.overload = .None := by
  unfold server.reply.fixed
  rw [hf, bind_ok, hc, bind_ok, hs, bind_ok]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

end DhcpServerReply
