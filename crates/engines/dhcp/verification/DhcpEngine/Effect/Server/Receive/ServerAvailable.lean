import FictionetEngineDhcp

/-! # `receive::Server::available`, the one place proofs read it

`Server::available pool key a`: `receive::available` over the server's
tables (`Server::tables`).

Form: straight-line (one outcome). `server_available_eq` is its equation
lemma, with the tables' answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

variable {M B O D Pl J : Type}

/-- The effect lemma of `receive::Server::available`. -/
theorem server_available_eq (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (pool : Usize) (key : server.Key) (a : U32) (t : server.receive.Tables)
    (ht : server.receive.Server.tables inst s = ok t) :
    server.receive.Server.available inst s pool key a = server.receive.available t pool key a := by
  unfold server.receive.Server.available
  rw [ht, bind_ok]

end DhcpServerRecv
