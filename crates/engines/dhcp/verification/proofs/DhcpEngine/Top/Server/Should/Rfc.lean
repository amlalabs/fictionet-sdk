import DhcpEngine.Top.Server.Rfc
import DhcpEngine.Top.Server.Should

/-! # The server's SHOULDs, as the RFC spec states them

`server_shoulds_rfc` is `DhcpServerShould.server_meets_shoulds` over the notations
of `DhcpEngine.Top.Server.Statement`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

/-- `MeetsShoulds` for every memory is the written-out statement. -/
theorem rfc_of_shoulds (h : ∀ {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J),
    DhcpServerShould.MeetsShoulds inst) : srvShouldsRfc server.Server.tick := by
  intro M B O D Pl J inst hb ho hd hp hj config arenas now restored s0 hs0 n st ticks ms done payload iface
    out outcome out' h0 hcalls i hi
  have hc : ∀ i < n, DhcpServerView.Called inst (st i)
      (if ticks i then .tick (ms i) else .recv (payload i) (iface i) (out i))
      (if ticks i then .ticked (done i) else .received (outcome i) (out' i)) (st (i + 1)) := by
    intro i hi
    have hi' := hcalls i hi
    cases hk : ticks i <;> simp only [hk] at hi' <;> exact hi'
  obtain ⟨htick, hrecv⟩ := h inst hb ho hd hp hj config arenas now restored s0 hs0 n st _ _ h0 hc i hi
  refine ⟨fun hk hdn => ?_, fun hk x hx => ?_⟩
  · exact htick (ms i) (by simp [hk]) (by simp [hk, hdn])
  · exact hrecv (payload i) (iface i) (out i) (outcome i) (out' i) (by simp [hk]) (by simp [hk])
      x hx

/-- The server's SHOULDs, stated against the RFC spec alone: in every run
of the translated server from `Builder::build_in`, on every setting it
accepts and every lawful memory, every `tick` that reports `true` lets go
of the offers that timed out (`Dhcp.OfferReclaimShould`), and every reply
keeps the administrator's order of the address lists and static routes
selected for the client (`Dhcp.PreferenceOrderShould`,
`Dhcp.StaticRouteOrderShould`). -/
theorem server_shoulds_rfc : srvShouldsRfc server.Server.tick :=
  rfc_of_shoulds (fun inst => DhcpServerShould.server_meets_shoulds inst)

end DhcpEngineRfc
