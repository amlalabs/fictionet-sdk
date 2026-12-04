import DhcpEngine.Step.Server.Call
import DhcpEngine.Step.Server.Read
import DhcpEngine.Step.Server.Discover
import DhcpEngine.Step.Server.Request
import DhcpEngine.Step.Server.Nak
import DhcpEngine.Step.Server.Notice
import DhcpEngine.Step.Server.Inform
import DhcpEngine.Step.Server.Inform.None
import DhcpEngine.Step.Server.Tick
import DhcpEngine.Step.Server.Restore
import DhcpEngine.Lemmas.Server.Grant.Reply

/-! # The DHCP server meets the RFC

`server_meets_rfc`: every run of the translated server
(`engines/dhcp/src/server.rs`) from `Server::new`, on every configuration
the constructor accepts and every lawful memory, makes a trace
`Dhcp.ServerRunOk` allows (`DhcpServerView.MeetsRfc`). It puts together the
method contracts: `read_contract`, `discover_contract`, `request_contract`
(with `nak_contract`), `decline_contract`, `release_contract`,
`inform_contract` (with `inform_reply_contract`), `tick_contract`,
`tick_false` and `new_contract`; `discover_contract` and `request_contract`
build their replies through `grant_contract`, the contract of `grant` (the
DHCPOFFER and the DHCPACK of a DHCPREQUEST). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerStep

namespace DhcpServerTop

/-- Every call of the translated server from a state the invariant holds
in keeps it and makes a step the RFC spec allows (`CallContract`), from the
method contracts. -/
theorem server_call_contract {M B O D J : Type} (inst : server.Memory M B O D J) :
    DhcpServerRun.CallContract inst :=
  DhcpServerCall.call_contract DhcpServerRead.read_contract
    (DhcpServerDiscover.discover_contract DhcpServerGrantReply.grant_contract inst)
    (DhcpServerRequest.request_contract inst DhcpServerGrantReply.grant_contract
      (DhcpServerNak.nak_contract inst))
    (DhcpServerNotice.decline_contract inst) (DhcpServerNotice.release_contract inst)
    (DhcpServerInform.inform_contract inst DhcpServerInformNone.inform_reply_contract)
    (DhcpServerTick.tick_contract inst) (DhcpServerTick.tick_false inst)

/-- The top theorem: every run of the translated server is one the RFC
spec allows. -/
theorem server_meets_rfc {M B O D J : Type} (inst : server.Memory M B O D J) : MeetsRfc inst :=
  DhcpServerRun.meets_rfc_of inst (server_call_contract inst) (DhcpServerRestore.new_contract inst)

#print axioms server_meets_rfc

end DhcpServerTop
