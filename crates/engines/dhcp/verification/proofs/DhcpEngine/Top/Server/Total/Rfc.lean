import DhcpEngine.Top.Server.Rfc
import DhcpEngine.Top.Server.Total

/-! # The server never panics, as the RFC spec states it

`server_never_panics_rfc` is `DhcpServerTop.server_meets_rfc` with
`DhcpServerTotal.server_never_panics`, over the notations of
`DhcpEngine.Top.Server.Statement`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

/-- The server's top theorem with panic freedom, stated against the RFC
spec alone: every run of the translated server from `Builder::build_in` is a
trace `Dhcp.ServerRunOk` allows, and from every state a run reaches every
`tick` and every `receive` returns. -/
theorem server_never_panics_rfc : srvRunsTotal server.Server.tick := by
  intro M B O D Pl J inst hb ho hd hp hj config arenas now restored s0 hs0 n st ticks ms done payload iface
    out outcome out' h0 hcalls
  obtain ⟨hrefs, hrun⟩ := server_meets_rfc_rfc inst hb ho hd hp hj config arenas now restored s0 hs0 n st
    ticks ms done payload iface out outcome out' h0 hcalls
  refine ⟨hrefs, hrun, ?_⟩
  have hc : ∀ i < n, DhcpServerView.Called inst (st i)
      (if ticks i then .tick (ms i) else .recv (payload i) (iface i) (out i))
      (if ticks i then .ticked (done i) else .received (outcome i) (out' i)) (st (i + 1)) := by
    intro i hi
    have hi' := hcalls i hi
    cases hk : ticks i <;> simp only [hk] at hi' <;> exact hi'
  exact DhcpServerTotal.server_never_panics inst hb ho hd hp hj config arenas now restored s0 hs0 n st
    _ _ h0 hc

end DhcpEngineRfc
