import FictionetEngineDhcp

/-! # `receive::State::available`, the one place proofs read it

`Server::available pool key a`: `receive::available` over the server's
tables (`Server::tables`).

Form: straight-line (one outcome). `server_available_eq` is its equation
lemma, with the tables' answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The effect lemma of `receive::State::available`. -/
theorem server_available_eq (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (pool : Usize) (key : server.Key) (a : U32) (t : server.receive.Tables)
    (ht : server.receive.State.tables inst s = ok t) :
    server.receive.State.available inst s pool key a = server.receive.available t pool key a := by
  unfold server.receive.State.available
  rw [ht, bind_ok]

end DhcpServerRecv
