import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollPublicPollJoinLaws

/-! # IP goes on choosing its next hops from the same routes

So it does through a step of a transport, and when what it owes the host itself is settled. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop (routing)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp : Bool} {s after : p.State} {now : Time}
  {went : iface.Went} {finds : Prop}

theorem PublicTurnState.tcp_routed (here : PublicTurnState p isIp s finds) (goes : went = .Sent → finds)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev
      s.sockets = ok (went, after.toTuple)) :
    routing after.ifaceState.stack.ip.host = routing s.ifaceState.stack.ip.host := by
  obtain ⟨⟨_, at_, turn⟩, _⟩ := here
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, native⟩ :=
    (public_poll_step_laws p).tcpStep (turn.medium.trans (congrArg _ at_.lower.medium.symm)) ran _ at_ turn.synced
      turn.ready goes
  exact native.routed

theorem PublicTurnState.udp_routed (here : PublicTurnState p isIp s finds) (goes : went = .Sent → finds)
    (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev
      s.sockets = ok (went, after.toTuple)) :
    routing after.ifaceState.stack.ip.host = routing s.ifaceState.stack.ip.host := by
  obtain ⟨⟨_, at_, turn⟩, _⟩ := here
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, native⟩ :=
    (public_poll_step_laws p).udpStep (turn.medium.trans (congrArg _ at_.lower.medium.symm)) ran _ at_ turn.synced
      turn.ready goes
  exact native.routed

theorem PublicLoopState.inside_routed (here : PublicLoopState p isIp s) (settles : PhaseSettles p.tcp p.udp s after) :
    routing after.ifaceState.stack.ip.host = routing s.ifaceState.stack.ip.host := by
  obtain ⟨⟨_, at_, synced, _⟩, _⟩ := here
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, routed, -⟩ := (public_poll_step_laws p).inside settles _ at_ synced
  exact routed

end StackGlue.Poll
