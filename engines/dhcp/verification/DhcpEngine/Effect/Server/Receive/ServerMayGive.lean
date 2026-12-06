import FictionetEngineDhcp

/-! # `receive::Server::may_give`, the one place proofs read it

`Server::may_give pool key a`: `receive::may_give` over the server's
tables (`Server::tables`).

Form: straight-line (one outcome). `server_may_give_eq` is its equation
lemma, with the tables' answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

variable {M B O D Pl J : Type}

/-- The effect lemma of `receive::Server::may_give`. -/
theorem server_may_give_eq (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (pool : Usize) (key : server.Key) (a : U32) (t : server.receive.Tables)
    (ht : server.receive.Server.tables inst s = ok t) :
    server.receive.Server.may_give inst s pool key a = server.receive.may_give t pool key a := by
  unfold server.receive.Server.may_give
  rw [ht, bind_ok]

end DhcpServerRecv
