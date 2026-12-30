import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Reply.Dest

/-! # `reply::broadcast`, the one place proofs read it

`broadcast own`: from `own` to the limited broadcast (255.255.255.255), port 68,
broadcast on the link.

Form: straight-line (one outcome). `broadcast_eq` is its equation lemma;
`broadcast_is` reads its fields. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRoute

/-- The effect lemma of `reply::broadcast`. -/
theorem broadcast_eq (own : U32) :
    server.reply.broadcast own =
      ok {
        source := DhcpAddress.addr own, destination := DhcpAddress.broadcast, port := 68#u16,
        link := .Broadcast } := by
  simp [server.reply.broadcast]

theorem broadcast_is (own : U32) :
    ∃ d, server.reply.broadcast own = ok d ∧
      DestIs d (DhcpAddress.addr own) DhcpAddress.broadcast 68#u16 .Broadcast :=
  ⟨_, broadcast_eq own, { source := rfl, destination := rfl, port := rfl, link := rfl }⟩

end DhcpServerRoute
