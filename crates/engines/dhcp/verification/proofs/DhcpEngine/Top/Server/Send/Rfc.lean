import DhcpEngine.Top.Server.Rfc
import DhcpEngine.Top.Server.Send.Run

/-! # RFC 2131's SHOULDs on every reply, as the RFC spec states them

`server_send_should_rfc` is `DhcpServerSendRun.server_send_should` over the
notations of `DhcpEngine.Top.Server.Statement`.

`server_send_both_rfc` follows from it by `Dhcp.run_send_should_timers_both`:
every DHCPOFFER and DHCPACK to a DHCPREQUEST carries both timers wherever a
reply can carry them (`Dhcp.ServerRunTimersBoth`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

/-- `server_send_should` for every memory is the written-out statement. -/
theorem send_rfc_of : srvSendRfc server.Server.receive := by
  intro M B O D Pl J inst hb ho hd hp hj config arenas now restored s0 hs0 n st ticks ms done payload
    iface out outcome out' h0 hcalls
  have hc : ∀ i < n, DhcpServerView.Called inst (st i)
      (if ticks i then .tick (ms i) else .recv (payload i) (iface i) (out i))
      (if ticks i then .ticked (done i) else .received (outcome i) (out' i)) (st (i + 1)) := by
    intro i hi
    have hi' := hcalls i hi
    cases hk : ticks i <;> simp only [hk] at hi' <;> exact hi'
  have hrun := DhcpServerSendRun.server_send_should inst hb ho hd hp hj config arenas now restored
    s0 hs0 n st _ _ h0 hc
  unfold DhcpServerView.traceOf at hrun
  refine (congrArg (Dhcp.ServerRunSendShould _ _) ?_).mp hrun
  congr 1
  funext i
  dsimp only
  cases ticks i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases outcome i <;> (simp only [DhcpServerView.stepOf, db_eq]; try rfl)
  · simp only [↓reduceIte]
    cases done i <;> rfl

/-- RFC 2131's SHOULDs on the server's replies, stated against the RFC spec
alone: in every run of the translated server from `Builder::build_in`, on every
setting it accepts and every lawful memory, every reply meets
`Dhcp.ServerSendShould`, a DHCPACK to a SELECTING request measured against
the latest offer or the live binding for the requested address. -/
theorem server_send_should_rfc : srvSendRfc server.Server.receive := send_rfc_of

/-- RFC 2131 section 4.4.5 "The server SHOULD return T1 and T2" as first
stated (both timers in every DHCPOFFER and every DHCPACK to a DHCPREQUEST),
wherever it can hold: in every run of the translated server from
`Builder::build_in`, on every setting it accepts and every lawful memory,
such a reply carries T1 and T2 whenever a reply that differs from it only in
its unrequested timers and in content the server MAY leave out meets every
MUST and carries both (`Dhcp.TimersBothPossible`). -/
theorem server_send_both_rfc : srvBothRfc server.Server.receive := by
  intro M B O D Pl J inst hb ho hd hp hj config arenas now restored s0 hs0 n st ticks ms done payload
    iface out outcome out' h0 hcalls
  exact Dhcp.run_send_should_timers_both
    (send_rfc_of inst hb ho hd hp hj config arenas now restored s0 hs0 n st ticks ms done payload
      iface out outcome out' h0 hcalls)

end DhcpEngineRfc
