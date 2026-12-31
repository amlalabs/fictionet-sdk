import DhcpEngine.Top.Server.Statement
import DhcpEngine.Top.Server.Top

/-! # The DHCP server's top theorem, as the RFC spec states it

`server_meets_rfc_rfc` is `DhcpServerTop.server_meets_rfc` over the notations of
`DhcpEngine.Top.Server.Statement`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- `viewOf` is `srvView`. -/
theorem view_eq {X T : Type} (r : core.convert.AsRef X (Slice T)) (x : X) :
    DhcpServerView.viewOf r x = srvView r x := rfl

/-- `dbOf` is `srvDb`. -/
theorem db_eq (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J) :
    DhcpServerView.dbOf inst s = srvDb inst s := by
  rfl

/-- `MeetsRfc` for every memory is the written-out statement. -/
theorem rfc_of_meets (h : ∀ {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J),
    DhcpServerView.MeetsRfc inst) : srvRunsRfc server.Server.tick := by
  intro M B O D Pl J inst hb ho hd hp hj config arenas now restored s0 hs0 n st ticks ms done payload
    iface out outcome out' h0 hcalls
  have hc : ∀ i < n, DhcpServerView.Called inst (st i)
      (if ticks i then .tick (ms i) else .recv (payload i) (iface i) (out i))
      (if ticks i then .ticked (done i) else .received (outcome i) (out' i)) (st (i + 1)) := by
    intro i hi
    have hi' := hcalls i hi
    cases hk : ticks i <;> simp only [hk] at hi' <;> exact hi'
  obtain ⟨hrun, hrefs⟩ := h inst hb ho hd hp hj config arenas now restored s0 hs0 n st _ _ h0 hc
  refine ⟨fun i hi hk ho => ?_, ?_⟩
  · have hr := hrefs i hi (payload i) (iface i) (out i) (out' i) (by simp [hk]) (by simp [hk, ho])
    exact hr
  unfold DhcpServerView.traceOf at hrun
  refine (congrArg (Dhcp.ServerRunOk _ _) ?_).mp hrun
  congr 1
  funext i
  dsimp only
  cases ticks i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases outcome i <;> (simp only [DhcpServerView.stepOf, db_eq]; try rfl)
  · simp only [↓reduceIte]
    cases done i <;> rfl

/-- The server's top theorem, stated against the RFC spec alone: every run
of the translated server from `Builder::build_in`, on every setting it
accepts and every lawful memory, is a trace `Dhcp.ServerRunOk` allows. -/
theorem server_meets_rfc_rfc : srvRunsRfc server.Server.tick :=
  rfc_of_meets (fun inst => DhcpServerTop.server_meets_rfc inst)

end DhcpEngineRfc
