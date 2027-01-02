import StackProofs.Top.Glue.PollPublicPollJoinState
import TcpLayer.Top.Wake.ByClock

/-! # A step of the stack leaves TCP's clock no later than its own

TCP's clock is the latest time on its record, and a step adds nothing later than the clock it ran at. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines (callTime)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m next : PublicModel p} {seen : List (PublicObservation p)} {T : PollClock} {bound : Nat}
  {a b : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}

/-- TCP's clock as its record has it. -/
abbrev PublicTcpClock (m : PublicModel p) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) : Prop :=
  m.tcpRules.latest m.tcpLog = host.clock.val

theorem PublicTcpClock.step {state : p.State} (before : PublicTcpClock m a) (after : PublicTcpClock next b)
    (follows : m.Follows seen next) (timed : PublicOnClock state m next T) (early : a.clock.val ≤ bound)
    (now : callTime T.now ≤ bound) : b.clock.val ≤ bound := by
  obtain ⟨more, grown, at_, -⟩ := timed.tcp
  have added : m.tcpRules.latest more ≤ max _ (m.tcpRules.latest m.tcpLog) := IpLayerTop.latest_le_of_at _ _ _ at_
  unfold PublicTcpClock at before after
  rw [show next.tcpRules = m.tcpRules by rw [PublicModel.tcpRules, follows.base], grown, IpLayerTop.latest_append] at after
  omega

theorem PublicPollAt.tcp_clock {s : p.State} (at_ : PublicPollAt p s m) : PublicTcpClock m s.sockets.tcp.host :=
  (TcpTop.latest_eq_host_clock at_.tcp.1 :)

/-- A step of a poll takes TCP's clock no further than its own. -/
theorem PublicPollAt.tcp_clock_within {before after : p.State} (at_ : PublicPollAt p before m) (there : PublicPollAt p after next)
    (follows : m.Follows seen next) (timed : PublicOnClock after m next (pollClock before)) :
    after.sockets.tcp.host.clock.val ≤ max before.sockets.tcp.host.clock.val before.ifaceState.stack.last_now.val :=
  at_.tcp_clock.step there.tcp_clock follows timed (le_max_left ..) ((Nat.min_le_left ..).trans (le_max_right ..))

end StackGlue.Poll
