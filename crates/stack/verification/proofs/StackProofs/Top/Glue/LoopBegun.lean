import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicUdpRefusalTold
import StackProofs.Top.Glue.TcpClockKept

/-! # Where a poll that sends starts its egress loop

`LoopBegun`: `poll` receives first, and `poll_egress` only takes the clock, the routes and the reports. The loop starts at a
public state, with no wait of Link's over (`LoopBegun.pulled`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {timestamp : fictionet_core.Time}

/-- From `before`, a poll at `timestamp` comes to the start of its egress loop. -/
inductive LoopBegun (p : PublicProfile) (before : p.State) (timestamp : fictionet_core.Time) :
    (isIp udpEmpty received : Bool) → fictionet_core.Time → p.State → Prop
  | poll {input : PollEgressInput p.link p.ip p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
      (entry : pollBeforeEgress p.driver p.tcp p.udp before timestamp = ok input) :
      LoopBegun p before timestamp input.isIp input.udpEmpty input.received input.now input.state
  | egress {eff : fictionet_core.Time} {timed cfg : p.Iface} {synced : p.Sockets} {isIp changed swept : Bool} {start mid out : p.State}
      {answer : iface.PollResult}
      (run : StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff timed cfg synced isIp start mid changed swept
        answer out) : LoopBegun p before timestamp isIp false false eff start

namespace LoopBegun

variable {isIp udpEmpty received : Bool} {now : fictionet_core.Time} {start : p.State} {m : PublicModel p}

private theorem at_ (begun : LoopBegun p before timestamp isIp udpEmpty received now start) (reached : PublicReached p before m) :
    ∃ next, next.base = m.base ∧ PublicReached p start next ∧ PublicPulled p start next ∧
      isIp = isIpMediumBool start.ifaceState.stack.link.medium := by
  have laws := public_poll_step_laws p
  cases begun with
  | poll entry =>
    obtain ⟨_, _, _, _, saw, pulled, _⟩ := public_poll_before_egress_ran laws entry reached
    obtain ⟨medium, isIp, _⟩ := pollBeforeEgress_medium_and_isIp entry
    exact ⟨_, saw.follows.base, saw.there, pulled, isIp.trans (congrArg isIpMediumBool medium.symm)⟩
  | egress run =>
    obtain ⟨_, _, _, _, saw, pulled, _⟩ := public_standalone_egress_entered laws reached run
    exact ⟨_, saw.follows.base, saw.there, pulled, public_is_ip_medium run.medium⟩

/-- The loop starts at a public state, on the medium of the model. -/
theorem public_ (begun : LoopBegun p before timestamp isIp udpEmpty received now start) (reached : PublicReached p before m) :
    isIp = isIpMediumBool m.base.medium ∧ PublicLoopState p isIp start := by
  obtain ⟨_, base, there, ⟨synced, pulled⟩, kind⟩ := begun.at_ reached
  rw [there.lower.medium] at kind
  exact ⟨base ▸ kind, ⟨_, there, synced, kind⟩, _, pulled.1⟩

/-- No wait of Link's is over there. -/
theorem pulled (begun : LoopBegun p before timestamp isIp udpEmpty received now start) (reached : PublicReached p before m) :
    LinkPulled start.ifaceState :=
  have ⟨_, _, _, pulled, _⟩ := begun.at_ reached
  pulled.2

/-- TCP's clock is not past the stack's there, if it was not before and the stack's did not go back. -/
theorem tcp_clock (begun : LoopBegun p before timestamp isIp udpEmpty received now start) (reached : PublicReached p before m)
    (early : before.sockets.tcp.host.clock.val ≤ before.ifaceState.stack.last_now.val)
    (later : before.ifaceState.stack.last_now.val ≤ start.ifaceState.stack.last_now.val) :
    start.sockets.tcp.host.clock.val ≤ start.ifaceState.stack.last_now.val := by
  have laws := public_poll_step_laws p
  have within {next : PublicModel p} {seen T} (follows : m.Follows seen next) (timed : PublicOnClock start m next T)
      (there : PublicPollAt p start next) := PublicTcpClock.step (PublicPollAt.tcp_clock reached) there.tcp_clock follows timed
    (early.trans later) (timed.time ▸ Nat.min_le_left ..)
  cases begun with
  | poll entry =>
    obtain ⟨_, _, _, _, saw, _⟩ := public_poll_before_egress_ran laws entry reached
    exact within saw.follows saw.timed saw.there
  | egress run =>
    obtain ⟨_, _, _, _, saw, _⟩ := public_standalone_egress_entered laws reached run
    exact within saw.follows saw.timed saw.there

/-- UDP owes no refusal to a socket there. -/
theorem told (begun : LoopBegun p before timestamp isIp udpEmpty received now start) :
    start.sockets.udp.udp.send_error = none := by
  cases begun with
  | poll entry => exact poll_before_egress_told entry
  | egress run => exact run.entered.told

end LoopBegun

#print axioms LoopBegun.public_

end StackGlue.Poll
