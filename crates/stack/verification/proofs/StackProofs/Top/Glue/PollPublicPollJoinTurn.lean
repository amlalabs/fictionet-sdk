import StackProofs.Top.Glue.PollPublicPollJoinTurnRan
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollNetTraceSettings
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
    (was : PublicSynced p before m)
    {clock : StackDriven.IpState p.R p.MB → List PollIpEv → Prop} {control : Control} {H} {T : U64} {heard takes : Prop}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (joined : PublicJoinedSince m host T clock heard takes (publicView after control) H) :
    PublicStepFrame before after m ∧ after.ifaceState.stack.last_now = before.ifaceState.stack.last_now := by
  have synced := joined.synced at_ was
  obtain ⟨_, _, ⟨_, ⟨_, _, ⟨_, link, _⟩, _⟩, _⟩, _⟩ := joined
  obtain ⟨_, limit, generation⟩ := PublicTurnStep.unlimited step
  have medium : after.ifaceState.stack.link.medium = before.ifaceState.stack.link.medium := by
    have link₁ := link.1.1.1
    rw [m.base.linkRel] at link₁
    exact (configuredLinkRelForMedium_media link₁).1.trans at_.lower.medium.symm
  have marked : StackConfigGenMarked after.ifaceState.stack.config_gen := by
    rw [generation]; exact at_.lower.marked
  have table : UdpSocketOccupiedTable p.udp after.sockets.udp m.udpRows := by
    cases turn with
    | First => rw [(tcp_step_keeps_udp isIp p.driver p.tcp p.udp step).1]; exact at_.udp.carrier.table
    | Second =>
      obtain ⟨facade, rows⟩ := udp_step_rows p.storage.udpLayer.rows
        (fun _ request header run => at_.header_bound spec request header run) step
      exact at_.udp.carrier.table.drained (congrArg (·.udp) facade) rows
  have rooms : UdpRoomsMade p.udp after.sockets.udp := by
    cases turn with
    | First => exact at_.udp.rooms.tcpStep step
    | Second => exact at_.udp.rooms.udpStep p.storage.udpLayer p.storage.udpEntries step
  have queues : UdpSizesKept before.sockets.udp after.sockets.udp := by
    cases turn with
    | First => rw [(tcp_step_keeps_udp isIp p.driver p.tcp p.udp step).1]; exact ⟨rfl, rfl⟩
    | Second =>
      rw [(udp_step_rows p.storage.udpLayer.rows
        (fun _ request header run => at_.header_bound spec request header run) step).1]
      exact ⟨rfl, rfl⟩
  obtain ⟨ready, sameNow, sameClock, ⟨sources, addresses, sizes, _⟩, link, routes, context, changed⟩ :
      LowerStackReady after.ifaceState.stack ∧ after.ifaceState.now = before.ifaceState.now ∧
      after.ifaceState.stack.last_now = before.ifaceState.stack.last_now ∧
      UdpSourceCacheEq before.ifaceState.stack after.ifaceState.stack ∧
      (∀ {P}, LinkKeeps P → P before.ifaceState.stack.last_now before.ifaceState.stack.link →
        P after.ifaceState.stack.last_now after.ifaceState.stack.link) ∧
      SameSettled before.ifaceState.stack.ip after.ifaceState.stack.ip ∧
      after.ifaceState.cx = before.ifaceState.cx ∧ after.ifaceState.changed = before.ifaceState.changed := by
    cases turn with
    | First =>
      obtain ⟨ready, sameNow, sameClock⟩ := tcp_step_keeps_ready isIp p.driver p.tcp p.udp step at_.lower.ready
      exact ⟨ready, sameNow, sameClock, (tcp_step_send_kept step).1, (tcp_step_keeps_link ·.toLinkSendKeeps step),
        tcp_step_keeps_installed_routes isIp p.driver p.tcp p.udp step⟩
    | Second =>
      obtain ⟨ready, sameNow, sameClock⟩ := udp_step_keeps_ready isIp p.driver p.tcp p.udp step at_.lower.ready
      exact ⟨ready, sameNow, sameClock, (udp_step_send_kept step).1, (udp_step_keeps_link ·.toLinkSendKeeps step),
        udp_step_keeps_installed_routes isIp p.driver p.tcp p.udp step⟩
  exact ⟨{ ready, medium, marked, limit, changed, table, synced, link, context
           sources := at_.lower.sources.of_cache_eq sources addresses
           anyIpCopied := by rw [addresses, at_.lower.anyIpCopied, routes.anyIp]
           sizesCopied := by rw [sizes]; exact at_.lower.sizesCopied
           rooms, queues
           maxTime := by rw [sameClock]; exact at_.lower.maxTime
           timeRead := by rw [sameNow, sameClock]; exact at_.lower.timeRead
           installed := at_.lower.installed.of_same routes }, sameClock⟩

#print axioms PublicPollAt.turn_frame

end StackGlue.Poll
