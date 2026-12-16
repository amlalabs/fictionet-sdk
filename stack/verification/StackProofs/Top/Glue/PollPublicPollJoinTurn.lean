import StackProofs.Top.Glue.PollPublicPollJoinTurnRan
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollPublicPollJoinAnyIp
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsPoll

/-! # The transport turn of a poll

Each native TCP or UDP step of a turn is one step of the model: what each layer did, the
frame that went to the device if one did, and Link, IP and the route cache ready for the
step after it. That holds where the step stops the poll too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {before after : p.State} {turn : layer.Turn} {isIp : Bool}
  {now : time.Instant} {went : iface.Went}

/-- What a transport step leaves of the interface and the socket tables. -/
theorem PublicPollAt.turn_frame (spec : PublicIpSpec p)
    (step : PublicTurnStep turn isIp p.driver now before after went) (at_ : PublicPollAt p before m)
    {clock : StackDriven.IpState p.R p.MB → Prop} {control : Control} {H}
    (joined : PublicJoinedSince m clock (publicView after control) H) :
    PublicStepFrame before after m ∧ after.ifaceState.stack.last_now = before.ifaceState.stack.last_now := by
  obtain ⟨_, _, ⟨_, ⟨_, _, ⟨_, link⟩, ⟨⟨_, ip⟩, _⟩, _⟩, _⟩, ⟨_, _, ⟨_, tcp⟩, _⟩, _⟩ := joined
  have anyIp : after.ifaceState.stack.ip.host.config.any_ip = false := ipNativeUnified_any_ip_off ip.1
  obtain ⟨_, limit, generation⟩ := PublicTurnStep.unlimited step
  have medium : after.ifaceState.stack.link.medium = before.ifaceState.stack.link.medium := by
    rw [m.base.linkRel] at link
    exact (configuredLinkRelForMedium_media link).1.trans at_.lower.medium.symm
  have synced : PublicSynced p after m := by
    obtain ⟨_, _, top, _⟩ := id tcp
    exact top.clock_inv.device_mtu_eq
  have marked : StackConfigGenMarked after.ifaceState.stack.config_gen := by
    rw [generation]; exact at_.lower.marked
  have table : UdpSocketOccupiedTable p.udp after.sockets.udp m.base.udpRows := by
    cases turn with
    | First => rw [(tcp_step_keeps_udp isIp p.driver p.tcp p.udp step).1]; exact at_.udp.carrier.table
    | Second =>
      obtain ⟨facade, rows⟩ := udp_step_rows p.storage.udpLayer.rows ⟨_, at_.udp.carrier.table.rowCount⟩
        (fun _ request header run => at_.header_bound spec request header run) step
      exact at_.udp.carrier.table.drained (congrArg (·.udp) facade) rows
  have rooms : UdpRoomsMade p.udp after.sockets.udp := by
    cases turn with
    | First => exact at_.udp.rooms.tcpStep step
    | Second => exact at_.udp.rooms.udpStep p.storage.udpLayer p.storage.udpEntries step
  obtain ⟨ready, sameNow, sameClock, ⟨sources, addresses⟩, routes, context, _⟩ :
      LowerStackReady after.ifaceState.stack ∧ after.ifaceState.now = before.ifaceState.now ∧
      after.ifaceState.stack.last_now = before.ifaceState.stack.last_now ∧
      UdpSourceCacheEq before.ifaceState.stack after.ifaceState.stack ∧
      SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host ∧
      after.ifaceState.cx = before.ifaceState.cx ∧ after.ifaceState.changed = before.ifaceState.changed := by
    cases turn with
    | First =>
      obtain ⟨ready, sameNow, sameClock⟩ := tcp_step_keeps_ready isIp p.driver p.tcp p.udp step at_.lower.ready
      exact ⟨ready, sameNow, sameClock, tcp_step_keeps_cache step, tcp_step_keeps_installed_routes isIp p.driver p.tcp p.udp step⟩
    | Second =>
      obtain ⟨ready, sameNow, sameClock⟩ := udp_step_keeps_ready isIp p.driver p.tcp p.udp step at_.lower.ready
      exact ⟨ready, sameNow, sameClock, udp_step_keeps_cache step, udp_step_keeps_installed_routes isIp p.driver p.tcp p.udp step⟩
  exact ⟨{ ready, medium, marked, limit, table, synced
           sources := at_.lower.sources.of_cache_eq sources addresses
           anyIpCopied := by rw [addresses, at_.lower.anyIpCopied, at_.lower.any_ip_off, anyIp]
           rooms
           deviceMtu := by rw [context]
           maxTime := by rw [sameClock]; exact at_.lower.maxTime
           timeRead := by rw [sameNow, sameClock]; exact at_.lower.timeRead
           installed := at_.lower.installed.of_same routes }, sameClock⟩

/-- One step of either transport. -/
theorem public_transport_step (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p)
    (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) : PublicTransportStep p now before after := by
  intro m at_ synced ready
  obtain ⟨control, H, writes, joined, trace, frames, took, bypass⟩ :=
    at_.turn_wrote spec udpLaws m.base.linkMtu medium step synced ready
  obtain ⟨frame, sameClock⟩ := at_.turn_frame spec step joined
  have fresh : IpLast6FreshAtPollClock after.ifaceState.stack := by
    obtain ⟨_, _, ⟨_, ⟨_, _, _, ⟨_, clock⟩, _⟩, _⟩, _⟩ := joined
    exact ⟨fun live => by rw [sameClock]; exact clock.settled live, clock.fresh⟩
  have ran := PublicJoinedSince.ran at_ joined frame (shown := writes.map .transmitted)
    (device := PublicDeviceSent p now before after)
    (by intro o here; obtain ⟨_, _, rfl⟩ := List.mem_map.mp here; trivial)
    ⟨writes, trace, by simp [PublicObservation.device, List.filterMap_map]⟩
    (by rw [frames]; simp [PublicObservation.deviceLinkFrames, List.filterMap_map])
    (by
      intro op here
      obtain ⟨write, there, same⟩ := List.mem_map.mp here
      cases PublicObservation.transmitted.inj same
      exact at_.lower.medium.symm.trans (bypass op there))
    (.inl (by rw [took]; rfl))
    (by intro taken here; simp [PublicObservation.framesRead, List.filterMap_map] at here)
    (by intro taken here; simp [PublicObservation.framesOverLimit, List.filterMap_map] at here)
  exact ran.weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, fresh, h.2⟩

theorem public_tcp_step_law (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p) :
    PublicTcpStepLaw p :=
  fun medium step => public_transport_step (turn := .First) spec udpLaws medium step

theorem public_udp_step_law (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p) :
    PublicUdpStepLaw p :=
  fun medium step => public_transport_step (turn := .Second) spec udpLaws medium step

#print axioms PublicPollAt.turn_frame
#print axioms public_tcp_step_law
#print axioms public_udp_step_law

end StackGlue.Poll
