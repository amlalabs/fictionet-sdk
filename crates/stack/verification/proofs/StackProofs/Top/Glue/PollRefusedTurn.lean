import StackProofs.Top.Glue.InsideNoPlace
import StackProofs.Top.Glue.PollRefusedRun
import StackProofs.Top.Glue.PollTurnDispatch

/-! # Why a transport turn answered Full

In `TcpTurnRun` and `UdpTurnRun` every step but the last answered Sent, and the last one
gives the answer of the run. It answered Full because the device had no room, or because a
packet to the host itself found no place inside. -/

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

/-- One step or a turn, over the recording device: it answered `went` and left the interface `s`. The device refused a
frame, and the answer is Full. Or it refused none, and after a Full a packet to the host itself had no place inside. -/
def PublicTurnAnswered (driver : device.Device D) (now : time.Instant) (dev next : D) (went : iface.Went)
    (s : ifaceOn! lm im) (again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop) : Prop :=
  ∃ noFull : Bool, (noFull = false → went = .Full) ∧ (noFull = true → went = .Full → NoPlaceInside s) ∧
    PublicAnsweredRun driver now dev next (noFull = true) again

theorem PublicTurnAnswered.imp {dev next : D} {went : iface.Went} {s : ifaceOn! lm im}
    {again other : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (run : PublicTurnAnswered driver now dev next went s again) (so : ∀ a b, again a b → other a b) :
    PublicTurnAnswered driver now dev next went s other :=
  let ⟨noFull, refused, place, run⟩ := run
  ⟨noFull, refused, place, run.imp Iff.rfl so⟩

/-- Of a step that did not answer Full the device refused nothing. -/
theorem PublicTurnAnswered.unrefused {dev next : D} {went : iface.Went} {s : ifaceOn! lm im}
    {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (run : PublicTurnAnswered driver now dev next went s again) (sent : went ≠ .Full) :
    PublicAnsweredRun driver now dev next True again := by
  obtain ⟨noFull, refused, -, run⟩ := run
  cases noFull with
  | false => exact (sent (refused rfl)).elim
  | true => exact run.imp ⟨fun _ => trivial, fun _ => rfl⟩ fun _ _ => id

/-- A run of which the device refused nothing. -/
theorem PublicAnsweredRun.turn {dev next : D} {went : iface.Went} {s : ifaceOn! lm im}
    {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (run : PublicAnsweredRun driver now dev next True again) (sent : went ≠ .Full) :
    PublicTurnAnswered driver now dev next went s again :=
  ⟨true, nofun, fun _ full => (sent full).elim, run.imp ⟨fun _ => rfl, fun _ => trivial⟩ fun _ _ => id⟩

/-- A step that did not answer Full, and then the rest. -/
theorem PublicTurnAnswered.then {a b c : D} {first went : iface.Went} {mid s : ifaceOn! lm im}
    {one two whole : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (step : PublicTurnAnswered driver now a b first mid one) (sent : first ≠ .Full)
    (rest : PublicTurnAnswered driver now b c went s two) (join : ∀ x y z, one x y → two y z → whole x z) :
    PublicTurnAnswered driver now a c went s whole :=
  let ⟨noFull, refused, place, run⟩ := rest
  ⟨noFull, refused, place, (step.unrefused sent).then run ⟨And.right, fun h => ⟨trivial, h⟩⟩ join⟩

theorem PublicStepOrder.turnAnswered {bareTransport : Bool} {dev next : D} {went : iface.Went} {s : ifaceOn! lm im}
    {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (step : PublicStepOrder driver now bareTransport dev went entries calls next)
    (told : calls = [] → went = .Full → NoPlaceInside s)
    {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop} (all : ∀ l, again l (l ++ entries)) :
    PublicTurnAnswered driver now dev next went s again := by
  by_cases stays : went = .Full ∧ calls = []
  · obtain ⟨rfl, rfl⟩ := stays
    exact ⟨true, nofun, fun _ _ => told rfl rfl,
      _, _, step.order.1, step.order.2, step.asksOnly, ⟨fun _ => rfl, fun _ => .nil⟩, all⟩
  · have ran := step.answeredRun (fun full none_ => stays ⟨full, none_⟩) all
    by_cases full : went = .Full
    · exact ⟨false, fun _ => full, nofun, ran.imp ⟨fun no => (no full).elim, nofun⟩ fun _ _ => id⟩
    · exact (ran.imp ⟨fun _ => trivial, fun _ => full⟩ fun _ _ => id).turn full

theorem tcp_step_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp state now dev set =
      ok (went, state', dev', set')) :
    PublicTurnAnswered driver now dev dev' went state' fun a b =>
      iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set =
        ok (went, state', (dev', b), set') := by
  obtain ⟨_, _, step, told, all⟩ := tcp_step_recorded returned
  exact step.turnAnswered (fun none_ full => by
    subst full; exact (((told none_).resolve_left nofun).resolve_left nofun).stayed.no_place) all

theorem udp_step_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp state now dev set =
      ok (went, state', dev', set')) :
    PublicTurnAnswered driver now dev dev' went state' fun a b =>
      iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set =
        ok (went, state', (dev', b), set') := by
  obtain ⟨_, _, step, told, all⟩ := udp_step_recorded returned
  exact step.turnAnswered (fun none_ full => by
    subst full; exact (((told none_).resolve_left nofun).resolve_left nofun).stayed.no_place) all

theorem tcp_turn_run_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {udpMay before after : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay state dev set before state' dev' set' after went) :
    PublicTurnAnswered driver now dev dev' went state' fun a b =>
      TcpTurnRun isIp (recordingDevice driver) tcp udp now udpMay state (dev, a) set before state' (dev', b) set' after
        went := by
  induction run with
  | stop notSent step => exact (tcp_step_answered step).imp fun _ _ => .stop notSent
  | sentIdle step idle nz future =>
    exact (((tcp_step_answered step).unrefused nofun).imp Iff.rfl fun _ _ h => .sentIdle h idle nz future).turn nofun
  | sentYieldWake step idle nz due yield =>
    exact (tcp_step_answered step).imp fun _ _ h => .sentYieldWake h idle nz due yield
  | sentYield step idle yield => exact (tcp_step_answered step).imp fun _ _ h => .sentYield h idle yield
  | sentMoreWake step idle nz due noYield _ ih =>
    exact (tcp_step_answered step).then nofun ih
      fun _ _ _ h rest => .sentMoreWake h idle nz due noYield rest
  | sentMore step idle noYield _ ih =>
    exact (tcp_step_answered step).then nofun ih
      fun _ _ _ h rest => .sentMore h idle noYield rest

theorem udp_turn_run_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {tcpDue before after : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue state dev set before state' dev' set' after went) :
    PublicTurnAnswered driver now dev dev' went state' fun a b =>
      UdpTurnRun isIp (recordingDevice driver) tcp udp now tcpDue state (dev, a) set before state' (dev', b) set' after
        went := by
  induction run with
  | stop notSent step => exact (udp_step_answered step).imp fun _ _ => .stop notSent
  | sentYield step yield => exact (udp_step_answered step).imp fun _ _ h => .sentYield h yield
  | sentMore step noYield _ ih =>
    exact (udp_step_answered step).then nofun ih
      fun _ _ _ h rest => .sentMore h noYield rest

private theorem tcp_leg_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {eligible udpMay before after : Bool} {went : iface.Went}
    (returned : (if eligible then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp state now dev set udpMay before
      else ok (.Nothing, state, dev, set, before)) = ok (went, state', dev', set', after)) :
    PublicTurnAnswered driver now dev dev' went state' fun a b =>
      (if eligible then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set
        udpMay before else ok (.Nothing, state, (dev, a), set, before)) = ok (went, state', (dev', b), set', after) := by
  cases eligible with
  | false =>
    cases Library.ok_inj returned
    exact PublicAnsweredRun.turn (.stillOf (fun _ => rfl) trivial) nofun
  | true =>
    obtain ⟨_, _, _, run, done, rfl, rfl⟩ := tcp_turn_to_run returned
    exact (tcp_turn_run_answered run).imp fun _ _ again => tcp_turn_of_run again done

private theorem udp_leg_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {eligible tcpDue before after : Bool} {went : iface.Went}
    (returned : (if eligible then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp state now dev set tcpDue before
      else ok (.Nothing, state, dev, set, before)) = ok (went, state', dev', set', after)) :
    PublicTurnAnswered driver now dev dev' went state' fun a b =>
      (if eligible then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem (recordingDevice driver) tcp udp state now (dev, a) set
        tcpDue before else ok (.Nothing, state, (dev, a), set, before)) = ok (went, state', (dev', b), set', after) := by
  cases eligible with
  | false =>
    cases Library.ok_inj returned
    exact PublicAnsweredRun.turn (.stillOf (fun _ => rfl) trivial) nofun
  | true =>
    obtain ⟨_, run, rfl⟩ := udp_turn_to_run returned
    exact (udp_turn_run_answered run).imp fun _ _ again => udp_turn_of_run again

/-- One native transport turn, and why it answered Full. -/
theorem turn_answered {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {tcpDue udpMay before after : Bool} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp state now dev set (tcpDue, udpMay) before =
      ok (went, state', dev', set', after)) :
    PublicTurnAnswered driver now dev dev' went state' fun a b =>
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
      exact leg.imp fun _ _ again => by rw [again, Std.bind_ok]; rfl
    | Nothing =>
      exact leg.then nofun (udp_leg_answered (tcpDue := false) rest)
        fun _ _ _ again more => by rw [again, Std.bind_ok]; exact more
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    simp only [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn]
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv returned
    have leg := udp_leg_answered ran
    cases first with
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact leg.imp fun _ _ again => by rw [again, Std.bind_ok]; rfl
    | Nothing =>
      exact leg.then nofun (tcp_leg_answered (udpMay := false) rest)
        fun _ _ _ again more => by rw [again, Std.bind_ok]; exact more

#print axioms tcp_turn_run_answered
#print axioms udp_turn_run_answered
#print axioms turn_answered

end StackGlue.Poll
