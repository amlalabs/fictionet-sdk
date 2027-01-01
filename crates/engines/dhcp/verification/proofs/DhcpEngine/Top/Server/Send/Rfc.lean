import DhcpEngine.Top.Server.Runs
import DhcpEngine.Top.Server.Send.Run

/-! # RFC 2131's SHOULDs on every reply, as the RFC spec states them

`server_send_should_rfc` is `DhcpServerSendRun.send_prefix` over the
notations of `DhcpEngine.Top.Server.Statement`.

`server_send_both_rfc` follows from it by `Dhcp.run_send_should_timers_both`:
every DHCPOFFER and DHCPACK to a DHCPREQUEST carries both timers wherever a
reply can carry them (`Dhcp.ServerRunTimersBoth`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

/-- RFC 2131's SHOULDs on the server's replies, stated against the RFC spec
alone: in every run of the translated server from `Builder::build_in`, on every
setting it accepts and every lawful memory, every reply meets
`Dhcp.ServerSendShould`, a DHCPACK to a SELECTING request measured against
the latest offer or the live binding for the requested address. -/
theorem server_send_should_rfc : srvSendRfc server.Server.receive := by
  intro A M B O D Pl J Po Va Pa Cl Cs Su inst lawful b now arenas s0 run n st ticks time done payload
    iface out outcome out' start calls
  obtain ⟨config, runs⟩ := runs_of lawful run start calls
  have trace := (DhcpServerSendRun.send_prefix inst runs.laws config _ _ _ runs.start runs.fresh n
    runs.calls).2.2
  rwa [runs.trace_eq, selfOf_eq runs.rows, specCfg_eq runs.rows runs.rules] at trace

/-- RFC 2131 section 4.4.5 "The server SHOULD return T1 and T2" as first
stated (both timers in every DHCPOFFER and every DHCPACK to a DHCPREQUEST),
wherever it can hold: in every run of the translated server from
`Builder::build_in`, on every setting it accepts and every lawful memory,
such a reply carries T1 and T2 whenever a reply that differs from it only in
its unrequested timers and in content the server MAY leave out meets every
MUST and carries both (`Dhcp.TimersBothPossible`). -/
theorem server_send_both_rfc : srvBothRfc server.Server.receive := by
  intro A M B O D Pl J Po Va Pa Cl Cs Su inst lawful b now arenas s0 run n st ticks time done payload
    iface out outcome out' start calls
  exact Dhcp.run_send_should_timers_both
    (server_send_should_rfc inst lawful b now arenas s0 run n st ticks time done payload iface out
      outcome out' start calls)

end DhcpEngineRfc
