import FictionetEngineDns
import CoreProofs.Lemmas.AddressSame

/-! # `Rtt::is_for`, the one place proofs read it

`is_for` says whether an RTT cache row is for the pair `(local, remote)`:
the row's local address is `local`'s, whatever the port, and its remote
endpoint is `remote`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

set_option autoImplicit false

namespace DnsEffect.Lib

theorem rtt_is_for_eq (row : Rtt) (loc rem : Endpoint) :
    Rtt.is_for row loc rem =
      ok (decide (row.local.address = loc.address) && decide (row.remote = rem)) := by
  simp only [Rtt.is_for, AddressSame.address_eq, AddressSame.endpoint_eq, bind_ok]

end DnsEffect.Lib
