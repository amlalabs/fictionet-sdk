import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PublicPollStates
import StackProofs.Top.Glue.PollPublicPollJoinLaws

/-! # What a turn of the transports keeps

A turn is any number of steps of TCP and UDP, and between two steps TCP's table takes its next wake. One walk through
it, for a fact `Held` of the state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What each part of a turn does to a fact. -/
structure TurnKept (p : PublicProfile) (Held : p.State → Prop) : Prop where
  tcp : ∀ {s after : p.State} {isIp now went}, PublicTurnState p isIp s → Held s →
    iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple) → Held after
  udp : ∀ {s after : p.State} {isIp now went}, PublicTurnState p isIp s → Held s →
    iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple) → Held after
  /-- The table around TCP may change. -/
  withTcp : ∀ {s : p.State} {next : p.TcpTable}, Held s → next.host = s.sockets.tcp.host → Held (s.withTcp next)

namespace TurnKept

variable {p : PublicProfile} {Held : p.State → Prop} {isIp : Bool} {now : fictionet_core.Time} {went : iface.Went}

/-- What holds between two steps. -/
structure At (Held : p.State → Prop) (isIp : Bool) (s : p.State) : Prop where
  here : PublicTurnState p isIp s
  held : Held s

variable (kept : TurnKept p Held)

include kept

theorem around {s : p.State} {next : p.TcpTable} (at_ : At Held isIp s) (host : next.host = s.sockets.tcp.host) :
    At Held isIp (s.withTcp next) :=
  ⟨at_.here.table host, kept.withTcp at_.held host⟩

theorem tcp_one {s after : p.State} (at_ : At Held isIp s)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : At Held isIp after :=
  ⟨at_.here.tcp_step (public_poll_step_laws p) ran, kept.tcp at_.here at_.held ran⟩

private theorem udp_one {s after : p.State} (at_ : At Held isIp s)
    (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : At Held isIp after :=
  ⟨at_.here.udp_step (public_poll_step_laws p) ran, kept.udp at_.here at_.held ran⟩

variable {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {before marked : Bool}

private theorem tcp_run {udpMay : Bool}
    (run : TcpTurnRun isIp p.driver p.tcp p.udp now udpMay s dev set before s' dev' set' marked went) :
    At Held isIp ⟨s, dev, set⟩ → At Held isIp ⟨s', dev', set'⟩ := by
  have due {s : p.Iface} {dev : p.D} {set : p.Sockets} {wake} (at_ : At Held isIp ⟨s, dev, set⟩) :
      At Held isIp ⟨s, dev, { set with tcp := { set.tcp with due_at := wake } }⟩ :=
    kept.around (next := { set.tcp with due_at := wake }) at_ rfl
  induction run with
  | stop _ step => exact fun at_ => kept.tcp_one (after := ⟨_, _, _⟩) at_ step
  | sentIdle step | sentYield step => exact fun at_ => due (kept.tcp_one (after := ⟨_, _, _⟩) at_ step)
  | sentMore step _ _ _ _ ih => exact fun at_ => ih (due (kept.tcp_one (after := ⟨_, _, _⟩) at_ step))

private theorem udp_run {tcpDue : Bool}
    (run : UdpTurnRun isIp p.driver p.tcp p.udp now tcpDue s dev set before s' dev' set' marked went) :
    At Held isIp ⟨s, dev, set⟩ → At Held isIp ⟨s', dev', set'⟩ := by
  induction run with
  | stop _ step | sentYield step => exact fun at_ => kept.udp_one (after := ⟨_, _, _⟩) at_ step
  | sentMore step _ _ ih => exact fun at_ => ih (kept.udp_one (after := ⟨_, _, _⟩) at_ step)

/-- The part of a turn that is TCP's. -/
theorem tcp_turn {start after : p.State} {may : Bool} (at_ : At Held isIp start)
    (ran : iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev
      start.sockets may before = ok (went, after.ifaceState, after.dev, after.sockets, marked)) : At Held isIp after := by
  obtain ⟨_, _, _⟩ := after
  obtain ⟨_, _, _, run, done, rfl, -⟩ := tcp_turn_to_run ran
  exact kept.around (kept.tcp_run run at_) (public_egress_done done).1

/-- The part that is UDP's. -/
theorem udp_turn {start after : p.State} {due : Bool} (at_ : At Held isIp start)
    (ran : iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev
      start.sockets due before = ok (went, after.ifaceState, after.dev, after.sockets, marked)) : At Held isIp after := by
  obtain ⟨_, _, _⟩ := after
  obtain ⟨_, run, _⟩ := udp_turn_to_run ran
  exact kept.udp_run run at_

/-- **One turn**, of one packet or more. -/
theorem turn {start after : p.State} {one due may : Bool} (here : PublicTurnState p isIp start) (held : Held start)
    (ran : iface.egress.InterfaceOf.turn isIp one p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev
      start.sockets (due, may) before = ok (went, after.ifaceState, after.dev, after.sockets, marked)) : Held after :=
  (turn_keeps (Holds := At Held isIp) kept.tcp_turn kept.udp_turn ⟨here, held⟩ ran).held

#print axioms turn

end TurnKept

end StackGlue.Poll
