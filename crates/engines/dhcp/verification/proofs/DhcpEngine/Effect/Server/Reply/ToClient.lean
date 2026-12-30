import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Reply.Dest

/-! # `reply::to_client`, the one place proofs read it

`to_client own address`: from `own` to `address`, port 68, resolved on the
link.

Form: straight-line (one outcome). `to_client_eq` is its equation lemma;
`to_client_is` reads its fields. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRoute

/-- The effect lemma of `reply::to_client`. -/
theorem to_client_eq (own a : U32) :
    server.reply.to_client own a =
      ok { source := DhcpAddress.addr own, destination := DhcpAddress.addr a, port := 68#u16
           link := .Resolve } := by
  unfold server.reply.to_client
  simp only [DhcpAddress.from_bits_eq, bind_ok]

theorem to_client_is (own y : U32) :
    ∃ d, server.reply.to_client own y = ok d ∧ DestIs d (DhcpAddress.addr own)
      (DhcpAddress.addr y) 68#u16 .Resolve :=
  ⟨_, to_client_eq own y, { source := rfl, destination := rfl, port := rfl, link := rfl }⟩

end DhcpServerRoute
