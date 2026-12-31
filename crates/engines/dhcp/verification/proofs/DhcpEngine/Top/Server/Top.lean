import DhcpEngine.Step.Server.Call
import DhcpEngine.Step.Server.Read
import DhcpEngine.Step.Server.Discover
import DhcpEngine.Step.Server.Request
import DhcpEngine.Step.Server.Nak
import DhcpEngine.Step.Server.Notice
import DhcpEngine.Step.Server.Inform
import DhcpEngine.Step.Server.Inform.None
import DhcpEngine.Step.Server.Tick
import DhcpEngine.Lemmas.Server.Grant.Reply

/-! # The DHCP server meets the RFC

`server_meets_rfc`: every run of the translated server
(`crates/engines/dhcp/src/server.rs`) from a state its invariant holds in, on
every lawful memory, makes a trace `Dhcp.ServerRunOk` allows, and refuses a
datagram only for a `Refusal`. It puts together the method contracts: `read_contract`,
`discover_contract`, `request_contract` (with `nak_contract`), `decline_contract`,
`release_contract`, `inform_contract` (with `inform_reply_contract`), `tick_contract` and
`tick_false`; `discover_contract` and `request_contract` build their replies through
`grant_contract`, the contract of `grant` (the DHCPOFFER and the DHCPACK of a DHCPREQUEST). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep

namespace DhcpServerTop

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- Every call of the translated server from a state the invariant holds
in keeps it and makes a step the RFC spec allows (`CallContract`), from the
method contracts. -/
theorem server_call_contract (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) :
    DhcpServerRun.CallContract inst :=
  DhcpServerCall.call_contract DhcpServerRead.read_contract
    (DhcpServerDiscover.discover_contract DhcpServerGrantReply.grant_contract inst)
    (DhcpServerRequest.request_contract inst DhcpServerGrantReply.grant_contract
      (DhcpServerNak.nak_contract inst))
    (DhcpServerNotice.decline_contract inst) (DhcpServerNotice.release_contract inst)
    (DhcpServerInform.inform_contract inst DhcpServerInformNone.inform_reply_contract)
    (DhcpServerTick.tick_contract inst) (fun config s => DhcpServerTick.tick_false inst s config)

/-- Every run from an invariant state keeps the invariant, has a trace the RFC
spec allows, and refuses a datagram only for a `Refusal`. -/
theorem server_meets_rfc (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (laws : Laws inst)
    (config : server.config.Config) (st : Nat → server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (call : Nat → Call) (ans : Nat → Returned) (h0 : Inv inst config (st 0)) (n : Nat)
    (hcalls : ∀ i < n, Called inst (st i) config (call i) (ans i) (st (i + 1))) :
    Inv inst config (st n) ∧
      Dhcp.ServerRunOk (selfOf config) (specCfg config) (traceOf inst config st call ans n) ∧
      ∀ i < n, ∀ payload iface out out', call i = .recv payload iface out →
        ans i = .received .Refused out' → Refusal inst config (st i) payload out := by
  obtain ⟨inv, run, refused, -⟩ :=
    prefix_ok inst config (server_call_contract inst laws config) st call ans h0 n hcalls
  exact ⟨inv, run, refused⟩

end DhcpServerTop
