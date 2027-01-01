import DhcpEngine.Top.Server.Runs
import DhcpEngine.Top.Server.Top

/-! # The DHCP server's top theorem, as the RFC spec states it

`server_meets_rfc_rfc` is `DhcpServerTop.server_meets_rfc` over the notations of
`DhcpEngine.Top.Server.Statement`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

/-- The server's top theorem, stated against the RFC spec alone: every run
of the translated server from `Builder::build_in`, on every setting it
accepts and every lawful memory, is a trace `Dhcp.ServerRunOk` allows. -/
theorem server_meets_rfc_rfc : srvRunsRfc server.Server.step := by
  intro A M B O D Pl J Po Va Pa Cl Cs Su inst lawful b now arenas s0 run n st ticks time done payload
    iface out outcome out' start calls
  obtain ⟨config, runs⟩ := runs_of lawful run start calls
  obtain ⟨-, trace, refused⟩ :=
    DhcpServerTop.server_meets_rfc inst runs.laws config _ _ _ runs.start n runs.calls
  rw [runs.trace_eq, selfOf_eq runs.rows, specCfg_eq runs.rows runs.rules] at trace
  refine ⟨fun i lt recv no => ?_, trace⟩
  exact (refusal_eq runs.rows runs.rules (st i) (payload i) (out i)).mp
    (refused i lt (payload i) (iface i) (out i) (out' i) (by simp [callOf, recv])
      (by simp [returnOf, recv, no]))

end DhcpEngineRfc
