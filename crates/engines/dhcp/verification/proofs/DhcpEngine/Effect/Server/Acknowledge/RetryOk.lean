import DhcpEngine.Lemmas.Server.Lib

/-! # The binding check for a reply without a held offer -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J : Type}

/-- The other forms of DHCPREQUEST need no offer. A selecting retry
requires a live binding and compatible parameters. -/
theorem retry_ok_eq (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (kind : server.receive.RequestKind) (row : Option Usize)
    (ctx : server.select.Context) (params : server.Params) :
    server.acknowledge.Server.retry_ok inst s kind row ctx params =
      match kind with
      | .Selecting _ a => do
        let b ← server.acknowledge.Server.live_binding inst s row a
        match b with
        | none => ok false
        | some prior => do
          let conflict ← server.table.conflicts prior.params params false
          if conflict then ok false else server.select.retry_parameters ctx params
      | _ => ok true := by
  cases kind <;> rfl

end DhcpServerAck
