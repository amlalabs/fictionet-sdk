import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! # What every step of the egress loop keeps, the loop keeps

`TurnStepsKeep Q`: a TCP step and a UDP step each keep `Q` of the interface and the device, and so does a turn of the
transports. `EgressStepsKeep Q`: a lower step keeps it too, and so does the loop. The rest of the loop moves only the
sockets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

structure TurnStepsKeep (Q : iface.InterfaceOf R MB → D → Prop) (isIp : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop where
  tcp_step : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks} {went : iface.Went},
    iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set') →
      Q s dev → Q s' dev'
  udp_step : ∀ {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks} {went : iface.Went},
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set') →
      Q s dev → Q s' dev'

structure EgressStepsKeep (Q : iface.InterfaceOf R MB → D → Prop) (isIp : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop
    extends TurnStepsKeep Q isIp driver now tcp udp where
  lower_step : ∀ {s : iface.InterfaceOf R MB} {stack : Stack R MB} {dev dev' : D} {went : iface.Went},
    iface.egress.InterfaceOf.lower_step driver s.stack now dev = ok (went, stack, dev') →
      Q s dev → Q { s with stack } dev'

variable {Q : iface.InterfaceOf R MB → D → Prop} {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : time.Instant}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

namespace TurnStepsKeep

theorem tcpTurn (keep : TurnStepsKeep Q isIp driver now tcp udp) {s s' : iface.InterfaceOf R MB}
    {dev dev' : D} {set set' : Socks} {udpMay before changed : Bool} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay before =
      ok (went, s', dev', set', changed)) (holds : Q s dev) : Q s' dev' := by
  obtain ⟨_, _, _, run, -⟩ := tcp_turn_to_run ran
  generalize false = sent at run
  clear ran
  induction run with
  | stop _ step | sentIdle step | sentYield step | sentYieldWake step => exact keep.tcp_step step holds
  | sentMore step _ _ _ ih | sentMoreWake step _ _ _ _ _ ih => exact ih (keep.tcp_step step holds)

theorem udpTurn (keep : TurnStepsKeep Q isIp driver now tcp udp) {s s' : iface.InterfaceOf R MB}
    {dev dev' : D} {set set' : Socks} {tcpDue before changed : Bool} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue before =
      ok (went, s', dev', set', changed)) (holds : Q s dev) : Q s' dev' := by
  obtain ⟨_, run, -⟩ := udp_turn_to_run ran
  generalize false = sent at run
  clear ran
  induction run with
  | stop _ step | sentYield step => exact keep.udp_step step holds
  | sentMore step _ _ ih => exact ih (keep.udp_step step holds)

theorem turn (keep : TurnStepsKeep Q isIp driver now tcp udp) {s s' : iface.InterfaceOf R MB}
    {dev dev' : D} {set set' : Socks} {tcpDue udpMay before changed : Bool} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (tcpDue, udpMay) before =
      ok (went, s', dev', set', changed)) (holds : Q s dev) : Q s' dev' := by
  unfold iface.egress.InterfaceOf.turn at ran
  obtain ⟨tcpFirst, _, ran⟩ := Library.bind_ok_inv ran
  cases tcpFirst <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at ran
     obtain ⟨⟨s₁, dev₁, _, _, went₁⟩, first, ran⟩ := Library.bind_ok_inv ran
     simp only [uncurry_apply_pair] at ran
     have holds₁ : Q s₁ dev₁ := by
       split at first
       · obtain ⟨⟨_, _, _, _, _⟩, one, first⟩ := Library.bind_ok_inv first
         cases Library.ok_inj first
         first | apply keep.tcpTurn one holds | apply keep.udpTurn one holds
       · cases Library.ok_inj first; exact holds
     cases went₁ with
     | Sent | Retry | Full => cases Library.ok_inj ran; exact holds₁
     | Nothing =>
       dsimp only at ran
       split at ran
       · first | apply keep.tcpTurn ran holds₁ | apply keep.udpTurn ran holds₁
       · cases Library.ok_inj ran; exact holds₁)

end TurnStepsKeep

namespace EgressStepsKeep

theorem drain (keep : EgressStepsKeep Q isIp driver now tcp udp) {s : iface.InterfaceOf R MB} {stack : Stack R MB}
    {dev dev' : D} {before continues changed : Bool}
    (run : LowerDrain driver now s.stack dev before stack dev' continues changed) (holds : Q s dev) :
    Q { s with stack } dev' := by
  generalize from_ : s.stack = start at run
  induction run generalizing s with
  | idle step | retry step | blocked step => subst from_; exact keep.lower_step step holds
  | @sent _ mid _ _ _ _ _ _ _ step _ ih => subst from_; exact ih (s := { s with stack := mid }) (keep.lower_step step holds) rfl

abbrev reached : EgressAdvance State → State
  | .next state _ | .stop state _ _ => state

theorem round (keep : EgressStepsKeep Q isIp driver now tcp udp) {start : State} {before : Bool}
    {advance : EgressAdvance State}
    (ran : egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok advance)
    (holds : Q start.ifaceState start.dev) :
    Q (reached advance).ifaceState (reached advance).dev := by
  unfold egressRound egressRoundBody at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  split at ran
  swap
  · cases Library.ok_inj ran; exact holds
  obtain ⟨⟨went, _, _, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  have holds := keep.turn turned holds
  cases went with
  | Sent | Full => cases Library.ok_inj ran; exact holds
  | Nothing => obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran; cases Library.ok_inj ran; exact holds
  | Retry =>
    obtain ⟨⟨lower, _, _⟩, stepped, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    have holds := keep.lower_step stepped holds
    cases lower with
    | Retry | Nothing => cases Library.ok_inj ran; exact holds
    | Full =>
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran; exact holds
    | Sent =>
      obtain ⟨⟨continues, _, _, _⟩, drained, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair] at ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      have run := lower_drain_to_run drained
      have holds := keep.drain run holds
      have same := Library.ok_inj ((lower_drain_of_run run).symm.trans drained)
      rw [(Prod.mk.inj (Prod.mk.inj same).2).1] at holds
      cases continues <;> (cases Library.ok_inj ran; exact holds)

theorem rounds (keep : EgressStepsKeep Q isIp driver now tcp udp) {start out : State} {before changed resume : Bool}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed resume)
    (holds : Q start.ifaceState start.dev) : Q out.ifaceState out.dev := by
  induction run with
  | stop done => exact keep.round done holds
  | next advanced _ ih => exact ih (keep.round advanced holds)

theorem phase (keep : EgressStepsKeep Q isIp driver now tcp udp) {start out : State} {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (holds : Q start.ifaceState start.dev) : Q out.ifaceState out.dev := by
  cases run with
  | full lower => exact keep.drain lower holds
  | ready lower turns => exact keep.rounds turns (keep.drain lower holds)

theorem resume (keep : EgressStepsKeep Q isIp driver now tcp udp) {start out : State}
    (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out)
    (holds : Q start.ifaceState start.dev) : Q out.ifaceState out.dev := by
  induction run with
  | @stop start _ ready _ _ phase =>
    exact keep.phase (egress_phase_to_run (start := { start with sockets := ready }) phase) holds
  | @again start _ _ ready _ _ phase _ ih =>
    exact ih (keep.phase (egress_phase_to_run (start := { start with sockets := ready }) phase) holds)

/-- The whole loop. -/
theorem loop (keep : EgressStepsKeep Q isIp driver now tcp udp) {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    (holds : Q start.ifaceState start.dev) : Q out.ifaceState out.dev := by
  obtain ⟨_, _, resume, -, phase, tail⟩ := run
  have holds := keep.phase phase holds
  cases resume with
  | false => cases tail; exact holds
  | true => exact keep.resume tail holds

#print axioms loop

end EgressStepsKeep

end StackGlue.Poll
