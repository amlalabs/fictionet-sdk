import StackProofs.Top.Glue.PollEndRest
import StackProofs.Top.Glue.PollPublicPollJoinLaws

/-! # What a turn of the transports keeps

A turn is any number of steps of TCP and UDP, and between two steps TCP's table takes its next wake. One walk through
it, for a fact `Held` of the stack and the sockets. The turn starts where the layers below have nothing more to send
(`Rest`). Each step but the last one sent, so `Rest` holds before every step. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What each part of a turn does to a fact. -/
structure TurnKept (p : PublicProfile) (Rest : stackOn! p.link p.ip → Prop) (Held : stackOn! p.link p.ip → p.Sockets → Prop) : Prop where
  rest : ∀ {isIp now}, RestKept p isIp now Rest
  tcp : ∀ {s after : p.State} {isIp now went}, PublicTurnState p isIp s → Rest s.ifaceState.stack →
    Held s.ifaceState.stack s.sockets →
    iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple) → Held after.ifaceState.stack after.sockets
  udp : ∀ {s after : p.State} {isIp now went}, PublicTurnState p isIp s → Rest s.ifaceState.stack →
    Held s.ifaceState.stack s.sockets →
    iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple) → Held after.ifaceState.stack after.sockets
  /-- The table around TCP may change. -/
  table : ∀ {a ss} {next : p.TcpTable}, Held a ss → next.host = ss.tcp.host → Held a { ss with tcp := next }

namespace TurnKept

variable {p : PublicProfile} {Rest : stackOn! p.link p.ip → Prop} {Held : stackOn! p.link p.ip → p.Sockets → Prop} {isIp : Bool}
  {now : time.Instant} {went w : iface.Went}

/-- What holds after a step that answered `went`. -/
private structure At (Rest : stackOn! p.link p.ip → Prop) (Held : stackOn! p.link p.ip → p.Sockets → Prop) (isIp : Bool)
    (went : iface.Went) (s : p.State) : Prop where
  here : PublicTurnState p isIp s
  held : Held s.ifaceState.stack s.sockets
  rests : went ≠ .Retry → Rest s.ifaceState.stack

private theorem At.sent {s : p.State} (at_ : At Rest Held isIp .Sent s) : At Rest Held isIp w s :=
  { at_ with rests := fun _ => at_.rests nofun }

variable (kept : TurnKept p Rest Held)

include kept

private theorem around {s : p.State} {next : p.TcpTable} (at_ : At Rest Held isIp went s)
    (host : next.host = s.sockets.tcp.host) : At Rest Held isIp went (s.withTcp next) :=
  ⟨at_.here.table host, kept.table at_.held host, at_.rests⟩

private theorem tcp_one {s after : p.State} (at_ : At Rest Held isIp .Nothing s)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : At Rest Held isIp went after :=
  have rests := at_.rests nofun
  ⟨at_.here.tcp_step (public_poll_step_laws p) ran, kept.tcp at_.here rests at_.held ran,
    tcp_step_rests kept.rest rests ran⟩

private theorem udp_one {s after : p.State} (at_ : At Rest Held isIp .Nothing s)
    (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : At Rest Held isIp went after :=
  have rests := at_.rests nofun
  ⟨at_.here.udp_step (public_poll_step_laws p) ran, kept.udp at_.here rests at_.held ran,
    udp_step_rests kept.rest rests ran⟩

variable {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {before marked : Bool}

private theorem tcp_run {udpMay : Bool}
    (run : TcpTurnRun isIp p.driver p.tcp p.udp now udpMay s dev set before s' dev' set' marked went) :
    At Rest Held isIp .Nothing ⟨s, dev, set⟩ → At Rest Held isIp went ⟨s', dev', set'⟩ := by
  have due {s : p.Iface} {dev : p.D} {set : p.Sockets} {wake} (at_ : At Rest Held isIp .Sent ⟨s, dev, set⟩) :
      At Rest Held isIp .Sent ⟨s, dev, { set with tcp := { set.tcp with due_at := wake } }⟩ :=
    kept.around (next := { set.tcp with due_at := wake }) at_ rfl
  induction run with
  | stop _ step | sentYield step => exact fun at_ => kept.tcp_one (after := ⟨_, _, _⟩) at_ step
  | sentIdle step | sentYieldWake step => exact fun at_ => (due (kept.tcp_one (after := ⟨_, _, _⟩) at_ step)).sent
  | sentMoreWake step _ _ _ _ _ ih => exact fun at_ => ih (due (kept.tcp_one (after := ⟨_, _, _⟩) at_ step)).sent
  | sentMore step _ _ _ ih => exact fun at_ => ih (kept.tcp_one (after := ⟨_, _, _⟩) at_ step).sent

private theorem udp_run {tcpDue : Bool}
    (run : UdpTurnRun isIp p.driver p.tcp p.udp now tcpDue s dev set before s' dev' set' marked went) :
    At Rest Held isIp .Nothing ⟨s, dev, set⟩ → At Rest Held isIp went ⟨s', dev', set'⟩ := by
  induction run with
  | stop _ step | sentYield step => exact fun at_ => kept.udp_one (after := ⟨_, _, _⟩) at_ step
  | sentMore step _ _ ih => exact fun at_ => ih (kept.udp_one (after := ⟨_, _, _⟩) at_ step).sent

private theorem tcp_leg {due udpMay : Bool} (at_ : At Rest Held isIp .Nothing ⟨s, dev, set⟩)
    (ran : (if due then iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s now dev set udpMay before
      else ok (.Nothing, s, dev, set, before)) = ok (went, s', dev', set', marked)) :
    At Rest Held isIp went ⟨s', dev', set'⟩ := by
  cases due with
  | false => cases Library.ok_inj ran; exact at_
  | true =>
    obtain ⟨_, _, _, run, done, rfl, -⟩ := tcp_turn_to_run ran
    exact kept.around (kept.tcp_run run at_) (public_egress_done done).1

private theorem udp_leg {may tcpDue : Bool} (at_ : At Rest Held isIp .Nothing ⟨s, dev, set⟩)
    (ran : (if may then iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s now dev set tcpDue before
      else ok (.Nothing, s, dev, set, before)) = ok (went, s', dev', set', marked)) :
    At Rest Held isIp went ⟨s', dev', set'⟩ := by
  cases may with
  | false => cases Library.ok_inj ran; exact at_
  | true =>
    obtain ⟨_, run, -⟩ := udp_turn_to_run ran
    exact kept.udp_run run at_

/-- **One turn.** Where it sent, the layers below still have nothing more to send. -/
theorem turn {due may : Bool} (here : PublicTurnState p isIp ⟨s, dev, set⟩) (rests : Rest s.stack) (held : Held s.stack set)
    (ran : iface.egress.InterfaceOf.turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s now dev set (due, may) before =
      ok (went, s', dev', set', marked)) : Held s'.stack set' ∧ (went = .Sent → Rest s'.stack) := by
  have start : At Rest Held isIp .Nothing ⟨s, dev, set⟩ := ⟨here, held, fun _ => rests⟩
  suffices last : At Rest Held isIp went ⟨s', dev', set'⟩ from ⟨last.held, fun sent => last.rests (by simp [sent])⟩
  cases order : s.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ order] at ran
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv ran
    have leg := kept.tcp_leg start ran
    cases first with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact leg
    | Nothing => exact kept.udp_leg (tcpDue := false) leg rest
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ order] at ran
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv ran
    have leg := kept.udp_leg start ran
    cases first with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact leg
    | Nothing => exact kept.tcp_leg (udpMay := false) leg rest

#print axioms turn

end TurnKept

end StackGlue.Poll
