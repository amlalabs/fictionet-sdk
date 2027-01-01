import DhcpEngine.Top.Server.Runs
import DhcpEngine.Top.Server.Should

/-! # The server's SHOULDs, as the RFC spec states them

`server_shoulds_rfc` is `DhcpServerShould.server_meets_shoulds` over the notations
of `DhcpEngine.Top.Server.Statement`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

/-- The server's SHOULDs, stated against the RFC spec alone: in every run
of the translated server from `Builder::build_in`, on every setting it
accepts and every lawful memory, every `step` that reports `true` lets go
of the offers that timed out (`Dhcp.OfferReclaimShould`), and every reply
keeps the administrator's order of the address lists and static routes
selected for the client (`Dhcp.PreferenceOrderShould`,
`Dhcp.StaticRouteOrderShould`). -/
theorem server_shoulds_rfc : srvShouldsRfc server.Server.step := by
  intro A M B O D Pl J Po Va Pa Cl Cs Su inst lawful b now arenas s0 run n st ticks time done payload
    iface out outcome out' start calls
  obtain ⟨config, runs⟩ := runs_of lawful run start calls
  intro _ i lt
  obtain ⟨tick, recv⟩ :=
    DhcpServerShould.server_meets_shoulds inst runs.laws config _ _ _ runs.start n runs.calls i lt
  simp only [dbOf_eq runs.rows, specCfg_eq runs.rows runs.rules] at tick recv
  refine ⟨fun ticked yes => tick (time i) (by simp [callOf, ticked])
      (by simp [returnOf, ticked, yes]),
    fun received x reply => ?_⟩
  exact recv (payload i) (iface i) (out i) (outcome i) (out' i) (by simp [callOf, received])
    (by simp [returnOf, received]) x reply

end DhcpEngineRfc
