import StackProofs.Top.Glue.InsideSettled
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollUdpTurn

/-! # What each step of an egress loop keeps, the loop keeps

The one walk of the loop for a fact about its states. `Here` holds between any two steps, `Below` where Link and IP send,
and `Turn` where a transport may go next: after a drain of Link and IP that goes on, and after a transport's step. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- `Here` and `Turn` hold after each native step of an egress loop when they hold before it. -/
structure EgressKept (driver : device.Device D) (now : time.Instant) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (isIp : Bool) (Here Below Turn : State → Prop) : Prop where
  lower : ∀ {s : State} {went stack dev}, Below s →
    iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s.ifaceState.stack now s.dev = ok (went, stack, dev) →
    Below ⟨{ s.ifaceState with stack }, dev, s.sockets⟩
  /-- After a drain that goes on, with whatever UDP was handed since. -/
  drained : ∀ {s : State} {stack dev marked changed} {set : Socks}, Below s →
    LowerDrain driver now s.ifaceState.stack s.dev marked stack dev true changed →
    InsideSettled stack → Here ⟨{ s.ifaceState with stack }, dev, set⟩ → Turn ⟨{ s.ifaceState with stack }, dev, set⟩
  /-- What IP owes the host itself, at the head of a phase. -/
  settles : ∀ {s settled : State}, Here s → PhaseSettles tcp udp s settled → Below settled
  here : ∀ {s}, Below s → Here s
  settled : ∀ {s}, Below s → InsideSettled s.ifaceState.stack
  below : ∀ {s}, Turn s → Below s
  tcpStep : ∀ {s out : State} {went}, Turn s →
    iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets = ok (went, out.toTuple) →
      Turn out
  udpStep : ∀ {s out : State} {went}, Turn s →
    iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets = ok (went, out.toTuple) →
      Turn out
  /-- The socket table's own clock and deadline are not TCP's. -/
  facade : ∀ {s : State} {next : sockets.tcp.TcpSockets TM TE B G C O}, Turn s → next.host = s.sockets.tcp.host →
    next.entries = s.sockets.tcp.entries → Turn { s with sockets := { s.sockets with tcp := next } }
  pull : ∀ {s : State} {handed next}, Here s →
    sockets.udp.UdpSockets.pull_all udp s.sockets.udp s.ifaceState.stack.last_now = ok (handed, next) →
    Here { s with sockets := { s.sockets with udp := next } }
  pullPhase : ∀ {s : State} {quiet face set}, Here s →
    iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s.ifaceState s.sockets = ok (quiet, face, set) → Here ⟨face, s.dev, set⟩
  ends : SettleKeeps tcp udp Here

namespace EgressKept

variable {Here Below Turn : EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Prop}
  (kept : EgressKept driver now tcp udp isIp Here Below Turn)

include kept

private theorem drain {face : ifaceOn! lm im} {set : Socks} {a b : stackOn! lm im} {x y : D}
    {marked continues changed : Bool} (run : LowerDrain driver now a x marked b y continues changed) :
    Below ⟨{ face with stack := a }, x, set⟩ → Below ⟨{ face with stack := b }, y, set⟩ := by
  induction run with
  | idle step | retry step | blocked step => exact fun at_ => kept.lower at_ step
  | sent step _ ih => exact fun at_ => ih (kept.lower at_ step)

private theorem tcp_turn {s out : State} {may before after : Bool} {went : iface.Went} (at_ : Turn s)
    (run : iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets may before =
      ok (went, out.ifaceState, out.dev, out.sockets, after)) : Turn out := by
  have turns {i j : ifaceOn! lm im} {x y : D} {m n : Socks} {sent fin : Bool} {w : iface.Went}
      (run : TcpTurnRun isIp driver tcp udp now may i x m sent j y n fin w) : Turn ⟨i, x, m⟩ → Turn ⟨j, y, n⟩ := by
    induction run with
    | @stop _ s' _ d' _ set' _ _ _ step | @sentYield _ s' _ d' _ set' _ step =>
      exact fun at_ => kept.tcpStep (out := ⟨s', d', set'⟩) at_ step
    | @sentIdle _ s' _ d' _ set' _ _ step | @sentYieldWake _ s' _ d' _ set' _ _ step =>
      exact fun at_ => kept.facade (kept.tcpStep (out := ⟨s', d', set'⟩) at_ step) rfl rfl
    | @sentMore _ mid _ _ d _ _ set _ _ _ _ step _ _ _ ih =>
      exact fun at_ => ih (kept.tcpStep (out := ⟨mid, d, set⟩) at_ step)
    | @sentMoreWake _ mid _ _ d _ _ set _ _ _ _ _ step _ _ _ _ _ ih =>
      exact fun at_ => ih (kept.facade (kept.tcpStep (out := ⟨mid, d, set⟩) at_ step) rfl rfl)
  obtain ⟨i, d, _⟩ := out
  obtain ⟨_, _, _, ran, done, rfl, _⟩ := tcp_turn_to_run run
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · cases Library.ok_inj done; exact kept.facade (turns ran at_) rfl rfl
  · obtain ⟨_, _, done⟩ := Library.bind_ok_inv done
    cases Library.ok_inj done; exact kept.facade (turns ran at_) rfl rfl

private theorem udp_turn {s out : State} {due before after : Bool} {went : iface.Went} (at_ : Turn s)
    (run : iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets due before =
      ok (went, out.ifaceState, out.dev, out.sockets, after)) : Turn out := by
  have turns {i j : ifaceOn! lm im} {x y : D} {m n : Socks} {sent fin : Bool} {w : iface.Went}
      (run : UdpTurnRun isIp driver tcp udp now due i x m sent j y n fin w) : Turn ⟨i, x, m⟩ → Turn ⟨j, y, n⟩ := by
    induction run with
    | @stop _ s' _ d' _ set' _ _ _ step | @sentYield _ s' _ d' _ set' _ step =>
      exact fun at_ => kept.udpStep (out := ⟨s', d', set'⟩) at_ step
    | @sentMore _ mid _ _ d _ _ set _ _ _ _ step _ _ ih =>
      exact fun at_ => ih (kept.udpStep (out := ⟨mid, d, set⟩) at_ step)
  obtain ⟨_, ran, _⟩ := udp_turn_to_run run
  exact turns ran at_

private theorem turn {s out : State} {due waits before after : Bool} {went : iface.Went} (at_ : Turn s)
    (run : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets (due, waits) before =
      ok (went, out.ifaceState, out.dev, out.sockets, after)) : Turn out := by
  have tcpLeg {s out : State} {may before after : Bool} {went : iface.Went} (at_ : Turn s)
      (run : (if due then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets
          may before
        else ok (.Nothing, s.ifaceState, s.dev, s.sockets, before)) =
          ok (went, out.ifaceState, out.dev, out.sockets, after)) : Turn out := by
    split at run
    · exact kept.tcp_turn at_ run
    · obtain ⟨⟩ := out
      cases Library.ok_inj run; exact at_
  have udpLeg {s out : State} {due before after : Bool} {went : iface.Went} (at_ : Turn s)
      (run : (if waits then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets
          due before
        else ok (.Nothing, s.ifaceState, s.dev, s.sockets, before)) =
          ok (went, out.ifaceState, out.dev, out.sockets, after)) : Turn out := by
    split at run
    · exact kept.udp_turn at_ run
    · obtain ⟨⟩ := out
      cases Library.ok_inj run; exact at_
  cases order : s.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ order] at run
    obtain ⟨⟨first, i, d, set, _⟩, ran, rest⟩ := Library.bind_ok_inv run
    have mid := tcpLeg (out := ⟨i, d, set⟩) at_ ran
    cases first with
    | Nothing => exact udpLeg mid rest
    | _ => cases Library.ok_inj rest; exact mid
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ order] at run
    obtain ⟨⟨first, i, d, set, _⟩, ran, rest⟩ := Library.bind_ok_inv run
    have mid := udpLeg (out := ⟨i, d, set⟩) at_ ran
    cases first with
    | Nothing => exact tcpLeg mid rest
    | _ => cases Library.ok_inj rest; exact mid

private theorem pulled {s : State} {set : Socks} (at_ : Here s) (run : udpPulled udp s = ok set) :
    Here { s with sockets := set } := by
  obtain ⟨_, _, _, clock, pull, rfl⟩ := udpPulled_ran run
  obtain rfl := Library.ok_inj clock
  exact kept.pull at_ pull

private theorem retry_pull {s : State} {set : Socks} (at_ : Here s) (run : pullAfterRetry udp s = ok set) :
    Here { s with sockets := set } := by
  rcases pullAfterRetry_pulled run with ⟨_, rfl⟩ | ⟨_, run⟩
  · exact at_
  · exact kept.pulled at_ run

private theorem round {s : State} {prior : Bool} {went : EgressAdvance State} (at_ : Turn s)
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp s prior = ok went) :
    match went with
    | .next out _ => Turn out
    | .stop out _ _ => Here out := by
  unfold egressRound egressRoundBody at run
  obtain ⟨tick, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨table, _⟩, waiting, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain rfl : table = s.sockets.udp := by
    split at waiting
    · cases Library.ok_inj waiting; rfl
    · obtain ⟨_, _, waiting⟩ := Library.bind_ok_inv waiting
      cases Library.ok_inj waiting; rfl
  have clocked := kept.facade (next := { s.sockets.tcp with now := tick }) at_ rfl rfl
  split at run
  · obtain ⟨⟨went, face, dev, set, _⟩, turned, run⟩ := Library.bind_ok_inv run
    have after : Turn ⟨face, dev, set⟩ := kept.turn clocked turned
    simp only [uncurry_apply_pair] at run
    cases went with
    | Sent => cases Library.ok_inj run; exact after
    | Full | Nothing => cases Library.ok_inj run; exact kept.here (kept.below after)
    | Retry =>
      obtain ⟨⟨lower, stack, dev'⟩, step, run⟩ := Library.bind_ok_inv run
      have low := kept.lower (kept.below after) step
      simp only [uncurry_apply_pair] at run
      cases lower with
      | Retry | Nothing => cases Library.ok_inj run; exact kept.here low
      | Full =>
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact kept.retry_pull (kept.here low) pulled
      | Sent =>
        obtain ⟨⟨continues, face', dev'', _⟩, drained, run⟩ := Library.bind_ok_inv run
        have native := lower_drain_to_run drained
        obtain ⟨_, rfl⟩ : ∃ stack', { face with stack := stack' } = face' :=
          ⟨face'.stack, congrArg (fun r => r.2.1) (Library.ok_inj ((lower_drain_of_run native).symm.trans drained))⟩
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        have below := kept.drain (face := face) native low
        have done := kept.retry_pull (s := ⟨_, dev'', set⟩) (kept.here below) pulled
        cases continues with
        | false => cases Library.ok_inj run; exact done
        | true => cases Library.ok_inj run; exact kept.drained low native (kept.settled below) done
  · cases Library.ok_inj run; exact kept.here (kept.below clocked)

private theorem phase {s out : State} {before changed resume : Bool} (at_ : Here s)
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle s before out changed resume) : Here out := by
  have rounds {a b : State} {x y : Bool} {z : EgressEnd}
      (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a x b y z) : Turn a → Here b := by
    induction run with
    | stop ran => exact fun at_ => kept.round at_ ran
    | next ran _ ih => exact fun at_ => ih (kept.round at_ ran)
  refine run.keeps kept.ends fun {settled _ _ _} settles run => ?_
  have at_ := kept.settles at_ settles
  cases run with
  | full lower => exact kept.here (kept.drain (face := settled.ifaceState) lower at_)
  | ready lower turns =>
    have below := kept.drain (face := settled.ifaceState) lower at_
    exact rounds turns (kept.drained at_ lower (kept.settled below) (kept.here below))

/-- **The whole egress loop**, with the drain it starts with and the phases it resumes. -/
theorem loop {s out : State} {before changed : Bool} (at_ : Here s.begun)
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty s out before changed) : Here out :=
  run.keeps (Rel := fun a b => Here a → Here b) (fun first rest at_ => rest (first at_))
    (fun pulled at_ => kept.pullPhase at_ pulled) (fun ran at_ => kept.phase at_ ran) at_

end EgressKept

end StackGlue.Poll
