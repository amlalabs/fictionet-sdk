import StackProofs.Effect.Iface.Quiet
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! # Egress ends with no message IP can send, unless the device took no frame

The loop of egress ends when the device refuses a buffer, or when neither a transport nor IP has a
unit to send at the clock of the poll. A message still owed then waits: a retry holds it, or it was
put off at this clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- `out` is the device just after it refused a buffer. -/
def DeviceRefused (driver : device.Device D) (now : time.Instant) (out : D) : Prop :=
  ∃ dev len back, iface.egress.lent driver dev now len = ok (none, back) ∧ out = back none

variable {driver : device.Device D} {now : time.Instant} {isIp udpEmpty tcpIdle : Bool}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

private theorem lower_step_full {s s' : Stack R MB} {dev dev' : D}
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Full, s', dev')) :
    DeviceRefused driver now dev' := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, _, step⟩ := Library.bind_ok_inv step
  cases plan with
  | none => cases Library.ok_inj step
  | some plan =>
    change iface.egress.InterfaceOf.lower_send driver mid now dev plan = _ at step
    unfold iface.egress.InterfaceOf.lower_send at step
    obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
    obtain ⟨⟨loan, _⟩, lent, step⟩ := Library.bind_ok_inv step
    cases loan with
    | none => cases Library.ok_inj step; exact ⟨_, _, _, lent, rfl⟩
    | some _ =>
      obtain ⟨⟨_, _⟩, _, step⟩ := Library.bind_ok_inv step
      obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step

private theorem lower_drain_full {s s' : Stack R MB} {dev dev' : D} {before changed : Bool}
    (run : LowerDrain driver now s dev before s' dev' false changed) : DeviceRefused driver now dev' := by
  generalize ends : false = continues at run
  induction run with
  | idle | retry => cases ends
  | blocked step => exact lower_step_full step
  | sent _ _ ih => exact ih ends

private theorem tcp_step_full {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (.Full, s', dev', set')) :
    DeviceRefused driver now dev' := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareTcpIp.of_run prepares with
    | emit _ _ _ =>
      obtain ⟨⟨_, _, _, _⟩, send, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Tx.SendTcpIp.of_run send with
      | refused lent => cases Library.ok_inj rest; exact ⟨_, _, _, lent, rfl⟩
      | sent _ _ _ => cases Library.ok_inj rest
    | idle _ | later _ _ _ _ | never _ _ _ => cases Library.ok_inj rest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareTcpEth.of_run prepares with
    | emit _ _ _ _ _ =>
      obtain ⟨⟨_, _, _, _⟩, send, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Tx.SendTcpEth.of_run send with
      | refused lent => cases Library.ok_inj rest; exact ⟨_, _, _, lent, rfl⟩
      | sent _ _ _ => cases Library.ok_inj rest
    | idle _ | later _ _ _ _ | never _ _ _ | refused _ _ _ _ _ | unresolved _ _ _ _ => cases Library.ok_inj rest

private theorem udp_step_full {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (.Full, s', dev', set')) :
    DeviceRefused driver now dev' := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareUdpIp.of_run prepares with
    | emit _ _ _ =>
      obtain ⟨⟨_, _, _, _⟩, send, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Tx.SendUdpIp.of_run send with
      | refused lent => cases Library.ok_inj rest; exact ⟨_, _, _, lent, rfl⟩
      | sent _ _ _ => cases Library.ok_inj rest
    | idle _ | later _ _ _ _ | never _ _ _ => cases Library.ok_inj rest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareUdpEth.of_run prepares with
    | emit _ _ _ _ _ =>
      obtain ⟨⟨_, _, _, _⟩, send, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Tx.SendUdpEth.of_run send with
      | refused lent => cases Library.ok_inj rest; exact ⟨_, _, _, lent, rfl⟩
      | sent _ _ _ => cases Library.ok_inj rest
    | idle _ | later _ _ _ _ | never _ _ _ | refused _ _ _ _ _ | unresolved _ _ _ _ => cases Library.ok_inj rest

private theorem tcp_run_full {udpMay before after : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set before s' dev' set' after went) (full : went = .Full) :
    DeviceRefused driver now dev' := by
  induction run with
  | stop _ step => exact tcp_step_full (full ▸ step)
  | sentIdle | sentYieldWake | sentYield => cases full
  | sentMoreWake _ _ _ _ _ _ ih | sentMore _ _ _ _ ih => exact ih full

private theorem udp_run_full {tcpDue before after : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set before s' dev' set' after went) (full : went = .Full) :
    DeviceRefused driver now dev' := by
  induction run with
  | stop _ step => exact udp_step_full (full ▸ step)
  | sentYield => cases full
  | sentMore _ _ _ ih => exact ih full

private theorem tcp_leg_full {due udpMay before marked : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks}
    (run : (if due then iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay before
      else ok (.Nothing, s, dev, set, before)) = ok (.Full, s', dev', set', marked)) : DeviceRefused driver now dev' := by
  cases due with
  | false => cases Library.ok_inj run
  | true => obtain ⟨_, _, _, steps, _⟩ := tcp_turn_to_run run; exact tcp_run_full steps rfl

private theorem udp_leg_full {may tcpDue before marked : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks}
    (run : (if may then iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue before
      else ok (.Nothing, s, dev, set, before)) = ok (.Full, s', dev', set', marked)) : DeviceRefused driver now dev' := by
  cases may with
  | false => cases Library.ok_inj run
  | true => obtain ⟨_, steps, _⟩ := udp_turn_to_run run; exact udp_run_full steps rfl

private theorem turn_full {due waits before marked : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (due, waits) before =
      ok (.Full, s', dev', set', marked)) : DeviceRefused driver now dev' := by
  cases first : s.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    cases a with
    | Sent | Retry => cases Library.ok_inj rest
    | Full => cases Library.ok_inj rest; exact tcp_leg_full leg
    | Nothing => exact udp_leg_full (tcpDue := false) rest
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    cases a with
    | Sent | Retry => cases Library.ok_inj rest
    | Full => cases Library.ok_inj rest; exact udp_leg_full leg
    | Nothing => exact tcp_leg_full (udpMay := false) rest

/-- What holds where egress ends. -/
private abbrev Ended (driver : device.Device D) (now : time.Instant) (out : State) : Prop :=
  DeviceRefused driver now out.dev ∨ StackEffect.owesNow out.ifaceState.stack = false

private theorem round_ended {start out : State} {before changed : Bool} {ended : EgressEnd}
    (step : egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok (.stop out changed ended))
    (ends : ended.resumes = false) : Ended driver now out := by
  unfold egressRound egressRoundBody at step
  obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
  obtain ⟨due, _, step⟩ := Library.bind_ok_inv step
  obtain ⟨⟨_, waits⟩, _, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  split at step
  · obtain ⟨⟨went, _, _, _, _⟩, turn, step⟩ := Library.bind_ok_inv step
    cases went with
    | Sent => cases Library.ok_inj step
    | Nothing =>
      obtain ⟨_, on, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step; subst ends; exact .inr (StackEffect.goesOn_false on).1
    | Full => cases Library.ok_inj step; exact .inl (turn_full turn)
    | Retry =>
      obtain ⟨⟨lower, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
      cases lower with
      | Nothing | Retry => cases Library.ok_inj step; cases ends
      | Full =>
        obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
        cases Library.ok_inj step; exact .inl (lower_step_full sent)
      | Sent =>
        obtain ⟨⟨continues, _, _, _⟩, drain, step⟩ := Library.bind_ok_inv step
        obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
        cases continues with
        | false => cases Library.ok_inj step; exact .inl (lower_drain_full (lower_drain_to_run drain))
        | true => cases Library.ok_inj step
  · cases Library.ok_inj step; exact .inr ends

private theorem until_ended {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed ended)
    (ends : ended.resumes = false) : Ended driver now out := by
  induction run with
  | stop done => exact round_ended done ends
  | next _ _ ih => exact ih ends

private theorem phase_ended {start out : State} {before changed : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed false) :
    Ended driver now out := by
  refine run.keeps_end (Holds := fun out resume => resume = false → Ended driver now out) (fun run ends => ?_)
    (fun _ _ kept => kept) rfl
  cases run with
  | full lower => exact .inl (lower_drain_full lower)
  | ready _ turns => exact until_ended turns ends

private theorem resume_ended {start out : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out) :
    Ended driver now out := by
  induction run with
  | @stop start finish ready _ _ phase =>
    exact phase_ended (start := { start with sockets := ready }) (egress_phase_to_run phase)
  | again _ _ _ ih => exact ih

/-- **Egress that the device did not stop leaves IP no message but one that waits**: a retry holds
the first, or it was put off at the clock of this poll. -/
theorem egress_leaves_no_message {start out : State} {before changed : Bool}
    (run : iface.egress.InterfaceOf.egress_loop isIp driver tcp udp start.ifaceState now start.dev start.sockets before
      udpEmpty = ok (changed, out.toTuple)) :
    DeviceRefused driver now out.dev ∨
      out.ifaceState.stack.ip.host.icmp.len.val = 0 ∨ out.ifaceState.stack.ip.retry.isSome = true ∨
      out.ifaceState.stack.ip.deferred_at.val =
        max (Machines.callNow out.ifaceState.stack.last_now).val out.ifaceState.stack.ip.host.now.val := by
  obtain ⟨_, mid, resume, _, phase, rest⟩ := egress_loop_iff.mp run
  have ended : Ended driver now out := by
    cases resume with
    | true => exact resume_ended rest
    | false => obtain rfl : out = mid := rest; exact phase_ended phase
  exact ended.imp_right IpEffect.of_ipReady_false

#print axioms egress_leaves_no_message

end StackGlue.Poll
