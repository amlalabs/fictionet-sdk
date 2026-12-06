import DhcpEngine.Lemmas.Server.Lib

/-! # `notice::Server::named`, the one place proofs read it

`named request`: whether the request names one of the server's own
addresses as its server identifier (`own_address`); `false` without a valid
one.

Form: straight-line (one outcome). `named_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerNotice

/-- The effect lemma of `notice::Server::named`. -/
theorem named_eq {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)
    (s : server.Server M B O D Pl J) (r : server.request.Request) :
    server.notice.Server.named inst s r =
      match r.server_id with
      | .Valid sid => server.config.own_address s.config.pools sid
      | _ => ok false := by
  unfold server.notice.Server.named
  cases r.server_id <;> rfl

end DhcpServerNotice
