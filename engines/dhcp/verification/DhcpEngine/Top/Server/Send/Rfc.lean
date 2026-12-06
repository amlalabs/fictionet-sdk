import DhcpEngine.Top.Server.Rfc
import DhcpEngine.Top.Server.Send.Run

/-! # RFC 2131's SHOULDs on every reply, as the RFC spec states them

`server_send_should_rfc` is `DhcpServerSendRun.server_send_should` with
every view written out through `DhcpEngineServerRfc`'s notations, so that
its statement names only the translation, the RFC spec, Aeneas, Lean core
and `core/verification`. For every run of the translated server from
`Server::new`, on every configuration it accepts and every lawful memory,
the run's trace (the trace of `srvRunsRfc`) meets
`Dhcp.ServerRunSendShould`: every reply meets `Dhcp.ServerSendShould`
under the RFC 2131 section 4.3.1 selection (the 'message' option, no
'yiaddr' in a DHCPACK to a DHCPINFORM, T1 and T2 as `Dhcp.TimersReturned`
asks under the MUSTs), and a DHCPACK to a DHCPREQUEST carrying a 'server
identifier' has no configuration parameter in conflict with the DHCPOFFER
the run sent earlier to that client with the request's 'xid'
(`Dhcp.offerTo`, RFC 2131 section 3.1 step 4).

The statement takes `receive` as a parameter (`srvSendRfc`), so that
`DhcpEngineServerSendCheck`'s refutation states it over a mutant
`receive`.

`server_send_both_rfc` follows from it by `Dhcp.run_send_should_timers_both`:
every DHCPOFFER and DHCPACK to a DHCPREQUEST carries both timers wherever a
reply can carry them (`Dhcp.ServerRunTimersBoth`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

set_option quotPrecheck false

/-- Every run of the server whose `receive` is `receive`, from
`Server::new`, on every configuration and every lawful memory, makes a
trace (as in `srvRunsRfc`) the run rule `rule` holds on, with the
configuration's own addresses and its spec configuration. -/
scoped notation "srvRunRule " rule:max receive:max =>
  ∀ {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J),
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_BindingsSliceBindingInst
        inst.coreconvertAsMutSelf_BindingsSliceBindingInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
        inst.coreconvertAsMutSelf_OffersSliceOfferInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
        inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
        inst.coreconvertAsMutSelf_PlacesSlicePlaceInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_JoinedSliceU8Inst
        inst.coreconvertAsMutSelf_JoinedSliceU8Inst →
    ∀ (config : server.config.Config) (arenas : server.Arenas M B O D Pl J) (now : U64)
      (restored : server.Restored) (s0 : server.Server M B O D Pl J),
      server.Server.new inst config arenas now restored = ok (some s0) →
      ∀ (n : Nat) (st : Nat → server.Server M B O D Pl J) (ticks : Nat → Bool) (ms : Nat → U64)
        (done : Nat → Bool) (payload : Nat → Slice U8) (iface : Nat → U32)
        (out : Nat → Slice U8) (outcome : Nat → server.Outcome) (out' : Nat → Slice U8),
        st 0 = s0 →
        (∀ i < n, if ticks i then server.Server.tick inst (st i) (ms i) = ok (done i, st (i + 1))
          else (receive) inst (st i) (payload i) (iface i) (out i) =
            ok (outcome i, st (i + 1), out' i)) →
        (rule) (srvSelf config) (srvCfg config)
          ((List.range n).filterMap (fun i =>
            if ticks i then
              if done i then
                some (⟨srvNow (st (i + 1)), srvDb inst (st i), Dhcp.ServerRunEvent.tick,
                  srvDb inst (st (i + 1))⟩ : Dhcp.ServerRunStep)
              else none
            else
              match outcome i with
              | server.Outcome.Refused => none
              | o =>
                some (⟨srvNow (st i), srvDb inst (st i),
                  Dhcp.ServerRunEvent.recv (srvIp (iface i)) (srvMsg (srvOcts (payload i).val))
                    (srvReply (srvMsg (srvOcts (payload i).val)) o (out' i)),
                  srvDb inst (st (i + 1))⟩ : Dhcp.ServerRunStep)))

/-- Every run of the server whose `receive` is `receive` makes a trace
`Dhcp.ServerRunSendShould` holds on. -/
scoped notation "srvSendRfc " receive:max => srvRunRule Dhcp.ServerRunSendShould receive

/-- Every run of the server whose `receive` is `receive` makes a trace
`Dhcp.ServerRunTimersBoth` holds on. -/
scoped notation "srvBothRfc " receive:max => srvRunRule Dhcp.ServerRunTimersBoth receive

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
alone: in every run of the translated server from `Server::new`, on every
configuration it accepts and every lawful memory, every reply meets
`Dhcp.ServerSendShould`, a DHCPACK to a SELECTING request measured against
the DHCPOFFER the run sent the client with the request's 'xid'. -/
theorem server_send_should_rfc : srvSendRfc server.Server.receive := send_rfc_of

/-- RFC 2131 section 4.4.5 "The server SHOULD return T1 and T2" as first
stated (both timers in every DHCPOFFER and every DHCPACK to a DHCPREQUEST),
wherever it can hold: in every run of the translated server from
`Server::new`, on every configuration it accepts and every lawful memory,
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
