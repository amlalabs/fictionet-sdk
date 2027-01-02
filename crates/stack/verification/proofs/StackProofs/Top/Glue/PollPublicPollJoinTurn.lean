import StackProofs.Top.Glue.PollPublicPollJoinTurnRan
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollNetTraceSettings
import StackProofs.Top.Glue.PollNetTraceWriteProducerMedium
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollEgressSteps
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTurns
import StackProofs.Top.Glue.PollUdpSourceCacheTransportEgress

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
  {now : fictionet_core.Time} {went : iface.Went}

/-- What a transport step leaves of the interface and the socket tables. -/
theorem PublicPollAt.turn_frame (kind : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) (at_ : PublicPollAt p before m)
    (synced : PublicSynced p after m) :
    PublicStepFrame before after m ∧ after.ifaceState.stack.last_now = before.ifaceState.stack.last_now := by
  obtain ⟨_, limit, generation⟩ := PublicTurnStep.unlimited step
  have medium : after.ifaceState.stack.link.medium = before.ifaceState.stack.link.medium := by
    cases turn with
    | First => exact tcp_step_keeps_medium step
    | Second => exact udp_step_keeps_medium step
  have bare (bare : after.ifaceState.stack.link.medium = .Ip) : after.ifaceState.stack.lookups = .Last := by
    rw [medium] at bare
    have isIp_ : ¬ isIp = false := by rw [kind, bare]; exact nofun
    have same : after.ifaceState.stack.lookups = before.ifaceState.stack.lookups := by
      cases turn with
      | First => exact (tcp_step_lookups_left step).same isIp_
      | Second => exact (udp_step_lookups_left step).same isIp_
    exact same.trans (at_.lower.bare bare)
  have marked : StackConfigGenMarked after.ifaceState.stack.config_gen := by
    rw [generation]; exact at_.lower.marked
  have aged : UdpTableAged p.udp before.sockets.udp after.sockets.udp := by
    cases turn with
    | First => exact udpTcpStep_aged p.storage.udpLayer p.storage.udpEntries step
    | Second => exact udpStep_aged p.storage.udpLayer p.storage.udpEntries step
  have table := aged.steady.occupied at_.udp.carrier.table p.storage.udpLayer.rows
  have rooms := at_.udp.rooms.aged p.storage.udpEntries aged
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
  exact ⟨{ ready, medium, bare, marked, limit, changed, table, synced, link, context
           sources := at_.lower.sources.of_cache_eq sources addresses
           anyIpCopied := by rw [addresses, at_.lower.anyIpCopied, routes.anyIp]
           sizesCopied := by rw [sizes]; exact at_.lower.sizesCopied
           rooms
           maxTime := by rw [sameClock]; exact at_.lower.maxTime
           timeRead := by rw [sameNow, sameClock]; exact at_.lower.timeRead
           installed := at_.lower.installed.of_same routes }, sameClock⟩

#print axioms PublicPollAt.turn_frame

end StackGlue.Poll
