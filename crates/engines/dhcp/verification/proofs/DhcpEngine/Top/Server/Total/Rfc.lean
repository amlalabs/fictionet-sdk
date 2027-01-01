import DhcpEngine.Top.Server.Rfc
import DhcpEngine.Top.Server.Total

/-! # The server never panics, as the RFC spec states it

`server_never_panics_rfc` is `server_meets_rfc_rfc` with `DhcpServerTotal.call_total`, over the
notations of `DhcpEngine.Top.Server.Statement`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

/-- The server's top theorem with panic freedom, stated against the RFC
spec alone: every run of the translated server from `Builder::build_in` is a
trace `Dhcp.ServerRunOk` allows, and from every state a run reaches every
`step` and every `receive` returns. -/
theorem server_never_panics_rfc : srvRunsTotal server.Server.step := by
  intro A M B O D Pl J Po Va Pa Cl Cs Su inst lawful b now arenas s0 run n st ticks time done payload
    iface out outcome out' start calls
  obtain ⟨config, runs⟩ := runs_of lawful run start calls
  obtain ⟨refused, trace⟩ := server_meets_rfc_rfc inst lawful b now arenas s0 run n st ticks time done
    payload iface out outcome out' start calls
  obtain ⟨inv, -⟩ :=
    DhcpServerTop.server_meets_rfc inst runs.laws config _ _ _ runs.start n runs.calls
  obtain ⟨step, receive⟩ := DhcpServerTotal.call_total inst runs.laws config _ inv
  refine ⟨refused, trace, fun time => ?_, fun payload iface out => ?_⟩
  · obtain ⟨ms, read, -⟩ := Machines.as_millis_spec time
    obtain ⟨⟨d, s⟩, run⟩ := step ms
    refine ⟨(d, { st n with state := s }), ?_⟩
    rw [server.Server.step, runs.view, bind_ok, read, bind_ok, run, bind_ok]
    rfl
  · obtain ⟨⟨o, s, out'⟩, run⟩ := receive payload iface out
    refine ⟨(o, { st n with state := s }, out'), ?_⟩
    rw [server.Server.receive, runs.view, bind_ok, run, bind_ok]
    rfl

end DhcpEngineRfc
