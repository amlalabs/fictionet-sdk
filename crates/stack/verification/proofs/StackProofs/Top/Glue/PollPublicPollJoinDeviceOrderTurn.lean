import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderStep
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.LowerDrain

/-! # The device calls of a drain and of a transport turn

Each native run is the same run over the recording device: every step is the literal step
of the run, at its own state, and adds the entries of `PublicStepOrder`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}

/-- A native run from `dev` to `next` at the time `now`, over the recording device.
`again before after` is the same run with these lists beside the device. It adds the same
entries whatever the list was. -/
def PublicRecordedRun (driver : device.Device D) (now : time.Instant) (dev next : D)
    (again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop) : Prop :=
  ∃ entries calls, PublicDeviceOrder driver dev entries calls next ∧ (∀ call ∈ calls, call.now = now) ∧
    ∀ l, again l (l ++ entries)

theorem PublicRecordedRun.still {dev : D} {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (same : ∀ l, again l l) : PublicRecordedRun driver now dev dev again :=
  ⟨[], [], .done _, fun _ here => (nomatch here), fun l => by rw [List.append_nil]; exact same l⟩

theorem PublicRecordedRun.imp {dev next : D}
    {again other : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (run : PublicRecordedRun driver now dev next again) (so : ∀ a b, again a b → other a b) :
    PublicRecordedRun driver now dev next other := by
  obtain ⟨entries, calls, order, times, all⟩ := run
  exact ⟨entries, calls, order, times, fun l => so _ _ (all l)⟩

/-- One run after the other. -/
theorem PublicRecordedRun.then {a b c : D}
    {first second whole : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (one : PublicRecordedRun driver now a b first) (two : PublicRecordedRun driver now b c second)
    (join : ∀ x y z, first x y → second y z → whole x z) : PublicRecordedRun driver now a c whole := by
  obtain ⟨entries, calls, order, times, all⟩ := one
  obtain ⟨more, next, order', times', all'⟩ := two
  refine ⟨entries ++ more, calls ++ next, order.append order', fun call here => ?_, fun l => ?_⟩
  · exact (List.mem_append.mp here).elim (times call) (times' call)
  · rw [← List.append_assoc]; exact join _ _ _ (all l) (all' _)

theorem PublicStepOrder.run {bareTransport : Bool} {dev next : D} {went : iface.Went}
    {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (step : PublicStepOrder driver now bareTransport dev went entries calls next)
    {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop} (all : ∀ l, again l (l ++ entries)) :
    PublicRecordedRun driver now dev next again := ⟨entries, calls, step.order.1, step.order.2, all⟩

theorem lower_step_run {s s' : stackOn! lm im} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, s', dev')) :
    PublicRecordedRun driver now dev dev' fun a b =>
      iface.egress.InterfaceOf.lower_step lm.mem im.mem (recordingDevice driver) s now (dev, a) = ok (went, s', dev', b) := by
  obtain ⟨_, _, step, -, all⟩ := lower_step_recorded returned
  exact step.run all

theorem lower_drain_recorded {s s' : stackOn! lm im} {dev dev' : D} {before continues changed : Bool}
    (run : LowerDrain driver now s dev before s' dev' continues changed) :
    PublicRecordedRun driver now dev dev' fun a b =>
      LowerDrain (recordingDevice driver) now s (dev, a) before s' (dev', b) continues changed := by
  induction run with
  | idle step => exact (lower_step_run step).imp fun _ _ => .idle
  | retry step => exact (lower_step_run step).imp fun _ _ => .retry
  | blocked step => exact (lower_step_run step).imp fun _ _ => .blocked
  | sent step _ ih => exact (lower_step_run step).then ih fun _ _ _ => .sent

section Transport

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp : Bool}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem tcp_step_run {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp state now dev set =
      ok (went, state', dev', set')) :
    PublicRecordedRun driver now dev dev' fun a b =>
      iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set =
        ok (went, state', (dev', b), set') := by
  obtain ⟨_, _, step, -, all⟩ := tcp_step_recorded returned
  exact step.run all

private theorem udp_step_run {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp state now dev set =
      ok (went, state', dev', set')) :
    PublicRecordedRun driver now dev dev' fun a b =>
      iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set =
        ok (went, state', (dev', b), set') := by
  obtain ⟨_, _, step, -, all⟩ := udp_step_recorded returned
  exact step.run all

theorem tcp_turn_run_recorded {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {udpMay before after : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay state dev set before state' dev' set' after went) :
    PublicRecordedRun driver now dev dev' fun a b =>
      TcpTurnRun isIp (recordingDevice driver) tcp udp now udpMay state (dev, a) set before state' (dev', b) set' after
        went := by
  induction run with
  | stop notSent step => exact (tcp_step_run step).imp fun _ _ => .stop notSent
  | sentIdle step idle nz future => exact (tcp_step_run step).imp fun _ _ h => .sentIdle h idle nz future
  | sentYieldWake step idle nz due yield =>
    exact (tcp_step_run step).imp fun _ _ h => .sentYieldWake h idle nz due yield
  | sentYield step idle yield => exact (tcp_step_run step).imp fun _ _ h => .sentYield h idle yield
  | sentMoreWake step idle nz due noYield _ ih =>
    exact (tcp_step_run step).then ih fun _ _ _ h rest => .sentMoreWake h idle nz due noYield rest
  | sentMore step idle noYield _ ih =>
    exact (tcp_step_run step).then ih fun _ _ _ h rest => .sentMore h idle noYield rest

theorem udp_turn_run_recorded {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {tcpDue before after : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue state dev set before state' dev' set' after went) :
    PublicRecordedRun driver now dev dev' fun a b =>
      UdpTurnRun isIp (recordingDevice driver) tcp udp now tcpDue state (dev, a) set before state' (dev', b) set' after
        went := by
  induction run with
  | stop notSent step => exact (udp_step_run step).imp fun _ _ => .stop notSent
  | sentYield step yield => exact (udp_step_run step).imp fun _ _ h => .sentYield h yield
  | sentMore step noYield _ ih => exact (udp_step_run step).then ih fun _ _ _ h rest => .sentMore h noYield rest

private theorem tcp_leg_recorded {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {eligible udpMay before after : Bool} {went : iface.Went}
    (returned : (if eligible then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp state now dev set udpMay before
      else ok (.Nothing, state, dev, set, before)) = ok (went, state', dev', set', after)) :
    PublicRecordedRun driver now dev dev' fun a b =>
      (if eligible then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set
        udpMay before else ok (.Nothing, state, (dev, a), set, before)) = ok (went, state', (dev', b), set', after) := by
  cases eligible with
  | false => cases Library.ok_inj returned; exact .still fun _ => rfl
  | true =>
    obtain ⟨_, _, _, run, done, rfl, rfl⟩ := tcp_turn_to_run returned
    exact (tcp_turn_run_recorded run).imp fun _ _ again => tcp_turn_of_run again done

private theorem udp_leg_recorded {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {eligible tcpDue before after : Bool} {went : iface.Went}
    (returned : (if eligible then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp state now dev set tcpDue before
      else ok (.Nothing, state, dev, set, before)) = ok (went, state', dev', set', after)) :
    PublicRecordedRun driver now dev dev' fun a b =>
      (if eligible then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set
        tcpDue before else ok (.Nothing, state, (dev, a), set, before)) = ok (went, state', (dev', b), set', after) := by
  cases eligible with
  | false => cases Library.ok_inj returned; exact .still fun _ => rfl
  | true =>
    obtain ⟨_, run, rfl⟩ := udp_turn_to_run returned
    exact (udp_turn_run_recorded run).imp fun _ _ again => udp_turn_of_run again

/-- One native transport turn, with any number of steps of both transports. -/
theorem turn_recorded {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {tcpDue udpMay before after : Bool} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp state now dev set (tcpDue, udpMay) before =
      ok (went, state', dev', set', after)) :
    PublicRecordedRun driver now dev dev' fun a b =>
      iface.egress.InterfaceOf.turn isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set (tcpDue, udpMay)
        before = ok (went, state', (dev', b), set', after) := by
  cases turn : state.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    simp only [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn]
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv returned
    have leg := tcp_leg_recorded ran
    cases first with
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact leg.imp fun _ _ again => by rw [again, Std.bind_ok]; rfl
    | Nothing =>
      exact leg.then (udp_leg_recorded (tcpDue := false) rest) fun _ _ _ again more => by rw [again, Std.bind_ok]; exact more
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    simp only [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn]
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv returned
    have leg := udp_leg_recorded ran
    cases first with
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact leg.imp fun _ _ again => by rw [again, Std.bind_ok]; rfl
    | Nothing =>
      exact leg.then (tcp_leg_recorded (udpMay := false) rest) fun _ _ _ again more => by rw [again, Std.bind_ok]; exact more

end Transport

#print axioms PublicRecordedRun.then
#print axioms lower_drain_recorded
#print axioms turn_recorded

end StackGlue.Poll
