import StackProofs.Top.Glue.PollRefusedRun
import StackProofs.Top.Glue.PollTurnDispatch

/-! # Whether a transport turn answered Full

In `TcpTurnRun` and `UdpTurnRun` every step but the last answered Sent, and the last one
gives the answer of the run. So a step of a turn answered Full exactly when the turn did,
and that is exactly when the device was found without room. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp : Bool}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem tcp_step_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp state now dev set =
      ok (went, state', dev', set')) :
    PublicAnsweredRun driver now dev dev' (went ≠ .Full) fun a b =>
      iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set =
        ok (went, state', (dev', b), set') := by
  obtain ⟨_, _, step, all⟩ := tcp_step_recorded returned
  exact step.answeredRun all

theorem udp_step_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp state now dev set =
      ok (went, state', dev', set')) :
    PublicAnsweredRun driver now dev dev' (went ≠ .Full) fun a b =>
      iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set =
        ok (went, state', (dev', b), set') := by
  obtain ⟨_, _, step, all⟩ := udp_step_recorded returned
  exact step.answeredRun all

theorem tcp_turn_run_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {udpMay before after : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay state dev set before state' dev' set' after went) :
    PublicAnsweredRun driver now dev dev' (went ≠ .Full) fun a b =>
      TcpTurnRun isIp (recordingDevice driver) tcp udp now udpMay state (dev, a) set before state' (dev', b) set' after
        went := by
  induction run with
  | stop notSent step => exact (tcp_step_answered step).imp Iff.rfl fun _ _ => .stop notSent
  | sentIdle step idle nz future =>
    exact (tcp_step_answered step).imp ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
      fun _ _ h => .sentIdle h idle nz future
  | sentYieldWake step idle nz due yield =>
    exact (tcp_step_answered step).imp Iff.rfl fun _ _ h => .sentYieldWake h idle nz due yield
  | sentYield step idle yield => exact (tcp_step_answered step).imp Iff.rfl fun _ _ h => .sentYield h idle yield
  | sentMoreWake step idle nz due noYield _ ih =>
    exact (tcp_step_answered step).then ih ⟨fun h => h.2, fun h => ⟨fun x => (nomatch x), h⟩⟩
      fun _ _ _ h rest => .sentMoreWake h idle nz due noYield rest
  | sentMore step idle noYield _ ih =>
    exact (tcp_step_answered step).then ih ⟨fun h => h.2, fun h => ⟨fun x => (nomatch x), h⟩⟩
      fun _ _ _ h rest => .sentMore h idle noYield rest

theorem udp_turn_run_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {tcpDue before after : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue state dev set before state' dev' set' after went) :
    PublicAnsweredRun driver now dev dev' (went ≠ .Full) fun a b =>
      UdpTurnRun isIp (recordingDevice driver) tcp udp now tcpDue state (dev, a) set before state' (dev', b) set' after
        went := by
  induction run with
  | stop notSent step => exact (udp_step_answered step).imp Iff.rfl fun _ _ => .stop notSent
  | sentYield step yield => exact (udp_step_answered step).imp Iff.rfl fun _ _ h => .sentYield h yield
  | sentMore step noYield _ ih =>
    exact (udp_step_answered step).then ih ⟨fun h => h.2, fun h => ⟨fun x => (nomatch x), h⟩⟩
      fun _ _ _ h rest => .sentMore h noYield rest

private theorem tcp_leg_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {eligible udpMay before after : Bool} {went : iface.Went}
    (returned : (if eligible then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp state now dev set udpMay before
      else ok (.Nothing, state, dev, set, before)) = ok (went, state', dev', set', after)) :
    PublicAnsweredRun driver now dev dev' (went ≠ .Full) fun a b =>
      (if eligible then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set
        udpMay before else ok (.Nothing, state, (dev, a), set, before)) = ok (went, state', (dev', b), set', after) := by
  cases eligible with
  | false =>
    cases Library.ok_inj returned
    exact .stillOf (fun _ => rfl) fun h => (nomatch h)
  | true =>
    obtain ⟨_, _, _, run, done, rfl, rfl⟩ := tcp_turn_to_run returned
    exact (tcp_turn_run_answered run).imp Iff.rfl fun _ _ again => tcp_turn_of_run again done

private theorem udp_leg_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {eligible tcpDue before after : Bool} {went : iface.Went}
    (returned : (if eligible then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp state now dev set tcpDue before
      else ok (.Nothing, state, dev, set, before)) = ok (went, state', dev', set', after)) :
    PublicAnsweredRun driver now dev dev' (went ≠ .Full) fun a b =>
      (if eligible then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set
        tcpDue before else ok (.Nothing, state, (dev, a), set, before)) = ok (went, state', (dev', b), set', after) := by
  cases eligible with
  | false =>
    cases Library.ok_inj returned
    exact .stillOf (fun _ => rfl) fun h => (nomatch h)
  | true =>
    obtain ⟨_, run, rfl⟩ := udp_turn_to_run returned
    exact (udp_turn_run_answered run).imp Iff.rfl fun _ _ again => udp_turn_of_run again

/-- One native transport turn: it answered Full exactly when a call of it is `.noRoom`. -/
theorem turn_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {tcpDue udpMay before after : Bool} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp state now dev set (tcpDue, udpMay) before =
      ok (went, state', dev', set', after)) :
    PublicAnsweredRun driver now dev dev' (went ≠ .Full) fun a b =>
      iface.egress.InterfaceOf.turn isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set (tcpDue, udpMay)
        before = ok (went, state', (dev', b), set', after) := by
  cases turn : state.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    simp only [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn]
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv returned
    have leg := tcp_leg_answered ran
    cases first with
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact leg.imp Iff.rfl fun _ _ again => by rw [again, Std.bind_ok]; rfl
    | Nothing =>
      exact leg.then (udp_leg_answered (tcpDue := false) rest) ⟨fun h => h.2, fun h => ⟨fun x => (nomatch x), h⟩⟩
        fun _ _ _ again more => by rw [again, Std.bind_ok]; exact more
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    simp only [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn]
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv returned
    have leg := udp_leg_answered ran
    cases first with
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact leg.imp Iff.rfl fun _ _ again => by rw [again, Std.bind_ok]; rfl
    | Nothing =>
      exact leg.then (tcp_leg_answered (udpMay := false) rest) ⟨fun h => h.2, fun h => ⟨fun x => (nomatch x), h⟩⟩
        fun _ _ _ again more => by rw [again, Std.bind_ok]; exact more

#print axioms tcp_turn_run_answered
#print axioms udp_turn_run_answered
#print axioms turn_answered

end StackGlue.Poll
