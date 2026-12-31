import DhcpEngine.Lemmas.Server.Lib

/-! # `notice::State::named`, the one place proofs read it

`named request`: whether the request names one of the server's own
addresses as its server identifier (`own_address`); `false` without a valid
one.

Form: straight-line (one outcome). `named_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerNotice

/-- The effect lemma of `notice::State::named`. -/
theorem named_eq {M B O D Pl J Po Va Pa Cl Cs Su : Type}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (r : server.request.Request) :
    server.notice.State.named inst s config r =
      match r.server_id with
      | .Valid sid => server.config.own_address config.pools sid
      | _ => ok false := by
  unfold server.notice.State.named
  cases r.server_id <;> rfl

end DhcpServerNotice
