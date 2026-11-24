import DhcpEngineServerCall
import DhcpEngineServerRead
import DhcpEngineServerDiscover
import DhcpEngineServerRequest
import DhcpEngineServerNak
import DhcpEngineServerNotice
import DhcpEngineServerInform
import DhcpEngineServerInformNone
import DhcpEngineServerTick
import DhcpEngineServerRestore

/-! # The DHCP server meets the RFC

`server_meets_rfc`: every run of the translated server
(`engines/dhcp/src/server.rs`) from `Server::new`, on every configuration
the constructor accepts and every lawful memory, makes a trace
`Dhcp.ServerRunOk` allows (`DhcpServerView.MeetsRfc`). It puts together the
method contracts: `read_contract`, `discover_contract`, `request_contract`
(with `nak_contract`), `decline_contract`, `release_contract`,
`inform_contract` (with `inform_reply_contract`), `tick_contract`,
`tick_false` and `new_contract`.

`GrantContract`, the contract of `grant` (the DHCPOFFER and the DHCPACK of
a DHCPREQUEST), is the one premise left: `hg`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerStep

namespace DhcpServerTop

/-- The top theorem: every run of the translated server is one the RFC
spec allows, from `grant`'s contract. -/
theorem server_meets_rfc (hg : GrantContract) {M B O D : Type} (inst : server.Memory M B O D) :
    MeetsRfc inst :=
  DhcpServerCall.meets_rfc_of_contracts DhcpServerRead.read_contract
    (DhcpServerDiscover.discover_contract hg inst)
    (DhcpServerRequest.request_contract inst hg (DhcpServerNak.nak_contract inst))
    (DhcpServerNotice.decline_contract inst) (DhcpServerNotice.release_contract inst)
    (DhcpServerInform.inform_contract inst DhcpServerInformNone.inform_reply_contract)
    (DhcpServerTick.tick_contract inst) (DhcpServerTick.tick_false inst)
    (DhcpServerRestore.new_contract inst)

end DhcpServerTop
