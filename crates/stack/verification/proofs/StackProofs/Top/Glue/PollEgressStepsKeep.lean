import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! # What every step of the egress loop keeps, the loop keeps

`TurnStepsKeep Q`: a TCP step and a UDP step each keep `Q` of the interface and the device, and so does a turn of the
transports. `EgressStepsKeep Q`: a lower step keeps it too. The rest of a phase moves only the sockets, but for the end
of the reassemblies past their deadline when a drain stops at a full device: `EgressLoopKeep Q` has that step too.
Between two phases, a pull phase keeps `Q`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr

structure TurnStepsKeep (Q : ifaceOn! lm R MB → D → Prop) (isIp : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop where
  tcp_step : ∀ {s s' : ifaceOn! lm R MB} {dev dev' : D} {set set' : Socks} {went : iface.Went},
    iface.egress.InterfaceOf.tcp_step isIp lm.mem driver tcp udp s now dev set = ok (went, s', dev', set') →
      Q s dev → Q s' dev'
  udp_step : ∀ {s s' : ifaceOn! lm R MB} {dev dev' : D} {set set' : Socks} {went : iface.Went},
    iface.egress.InterfaceOf.udp_step isIp lm.mem driver tcp udp s now dev set = ok (went, s', dev', set') →
      Q s dev → Q s' dev'

structure EgressStepsKeep (Q : ifaceOn! lm R MB → D → Prop) (isIp : Bool) (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop
    extends TurnStepsKeep Q isIp driver now tcp udp where
  lower_step : ∀ {s : ifaceOn! lm R MB} {stack : stackOn! lm R MB} {dev dev' : D} {went : iface.Went},
    iface.egress.InterfaceOf.lower_step lm.mem driver s.stack now dev = ok (went, stack, dev') →
      Q s dev → Q { s with stack } dev'

/-- The turn of the lookups at the end of a phase keeps `Q` too. -/
structure EgressPhaseKeep (Q : ifaceOn! lm R MB → D → Prop) (isIp : Bool) (driver : device.Device D)
    (now : time.Instant) (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop
    extends EgressStepsKeep Q isIp driver now tcp udp where
  lookups : ∀ {s s' : ifaceOn! lm R MB} {dev : D}, LookupsTold s s' → Q s dev → Q s' dev

/-- `Q` holds, or held before the one end of the reassemblies past their deadline that follows a drain into a
full device and ends the loop. -/
def EgressEndsWith (Q : ifaceOn! lm R MB → D → Prop) (s : ifaceOn! lm R MB) (dev : D) : Prop :=
  Q s dev ∨ ∃ (before : ifaceOn! lm R MB) (ip : StackEffect.StackIp R MB), Q before dev ∧
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) before.stack.ip before.stack.last_now = ok ip ∧
    LookupsTold { before with stack := { before.stack with ip } } s

variable {Q : ifaceOn! lm R MB → D → Prop} {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : time.Instant}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

namespace TurnStepsKeep

theorem tcpTurn (keep : TurnStepsKeep Q isIp driver now tcp udp) {s s' : ifaceOn! lm R MB}
    {dev dev' : D} {set set' : Socks} {udpMay before changed : Bool} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.tcp_turn isIp lm.mem driver tcp udp s now dev set udpMay before =
      ok (went, s', dev', set', changed)) (holds : Q s dev) : Q s' dev' := by
  obtain ⟨_, _, _, run, -⟩ := tcp_turn_to_run ran
  generalize false = sent at run
  clear ran
  induction run with
  | stop _ step | sentIdle step | sentYield step | sentYieldWake step => exact keep.tcp_step step holds
  | sentMore step _ _ _ ih | sentMoreWake step _ _ _ _ _ ih => exact ih (keep.tcp_step step holds)

theorem udpTurn (keep : TurnStepsKeep Q isIp driver now tcp udp) {s s' : ifaceOn! lm R MB}
    {dev dev' : D} {set set' : Socks} {tcpDue before changed : Bool} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.udp_turn isIp lm.mem driver tcp udp s now dev set tcpDue before =
      ok (went, s', dev', set', changed)) (holds : Q s dev) : Q s' dev' := by
  obtain ⟨_, run, -⟩ := udp_turn_to_run ran
  generalize false = sent at run
  clear ran
  induction run with
  | stop _ step | sentYield step => exact keep.udp_step step holds
  | sentMore step _ _ ih => exact ih (keep.udp_step step holds)

theorem turn (keep : TurnStepsKeep Q isIp driver now tcp udp) {s s' : ifaceOn! lm R MB}
    {dev dev' : D} {set set' : Socks} {tcpDue udpMay before changed : Bool} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.turn isIp lm.mem driver tcp udp s now dev set (tcpDue, udpMay) before =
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

theorem drain (keep : EgressStepsKeep Q isIp driver now tcp udp) {s : ifaceOn! lm R MB} {stack : stackOn! lm R MB}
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
  | Sent | Full | Nothing => cases Library.ok_inj ran; exact holds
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

theorem rounds (keep : EgressStepsKeep Q isIp driver now tcp udp) {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed ended)
    (holds : Q start.ifaceState start.dev) : Q out.ifaceState out.dev := by
  induction run with
  | stop done => exact keep.round done holds
  | next advanced _ ih => exact ih (keep.round advanced holds)

end EgressStepsKeep

namespace EgressPhaseKeep

/-- A phase that resumes keeps `Q`, and one that stops ends with it. -/
theorem phase (keep : EgressPhaseKeep Q isIp driver now tcp udp) {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (holds : Q start.ifaceState start.dev) :
    EgressEndsWith Q out.ifaceState out.dev ∧ (resume = true → Q out.ifaceState out.dev) := by
  obtain ⟨_, _, _, run, settled⟩ := run
  have told := EgressEnd.settle_iface settled
  rw [EgressEnd.settle_dev settled]
  cases run with
  | full lower ended =>
    obtain rfl := EgressEnd.full_stops settled
    exact ⟨.inr ⟨_, _, keep.drain lower holds, ended, told⟩, nofun⟩
  | ready lower turns =>
    have kept := keep.lookups told (keep.rounds turns (keep.drain lower holds))
    exact ⟨.inl kept, fun _ => kept⟩

section Loop

variable (keep : EgressPhaseKeep Q isIp driver now tcp udp)
  (pull : ∀ {s s' : ifaceOn! lm R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {quiet : Bool} {dev : D},
    iface.InterfaceOf.pull_phase lm.mem tcp udp s set = ok (quiet, s', set') → Q s dev → Q s' dev)
include keep pull

/-- The phases taken again, when a pull phase keeps `Q` too. -/
theorem resume {start out : State} (run : ResumeRun driver now tcp udp isIp start out)
    (holds : Q start.ifaceState start.dev) : EgressEndsWith Q out.ifaceState out.dev := by
  induction run with
  | stop pulled ran => exact (keep.phase ran (pull pulled holds)).1
  | again pulled ran _ ih => exact ih ((keep.phase ran (pull pulled holds)).2 rfl)

/-- The whole loop. -/
theorem loop {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    (holds : Q start.ifaceState start.dev) : EgressEndsWith Q out.ifaceState out.dev := by
  obtain ⟨_, _, resume, -, phase, tail⟩ := run
  have ended := keep.phase phase holds
  cases resume with
  | false => cases tail; exact ended.1
  | true => exact keep.resume pull tail (ended.2 rfl)

end Loop

end EgressPhaseKeep

/-- The steps and the end of the reassemblies past their deadline each keep `Q`: a whole loop keeps it. -/
structure EgressLoopKeep (Q : ifaceOn! lm R MB → D → Prop) (isIp : Bool) (driver : device.Device D)
    (now : time.Instant) (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop
    extends EgressPhaseKeep Q isIp driver now tcp udp where
  expire : ∀ {s : ifaceOn! lm R MB} {ip : StackEffect.StackIp R MB} {dev : D},
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) s.stack.ip s.stack.last_now = ok ip →
      Q s dev → Q { s with stack := { s.stack with ip } } dev

namespace EgressLoopKeep

variable {Q : ifaceOn! lm R MB → D → Prop} {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : time.Instant}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

private theorem ends (keep : EgressLoopKeep Q isIp driver now tcp udp) {s : ifaceOn! lm R MB} {dev : D}
    (ended : EgressEndsWith Q s dev) : Q s dev := by
  rcases ended with holds | ⟨_, _, holds, ran, told⟩
  exacts [holds, keep.lookups told (keep.expire ran holds)]

theorem phase (keep : EgressLoopKeep Q isIp driver now tcp udp) {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (holds : Q start.ifaceState start.dev) : Q out.ifaceState out.dev :=
  keep.ends (keep.toEgressPhaseKeep.phase run holds).1

/-- The phases taken again, when a pull phase keeps `Q` too. -/
theorem resume (keep : EgressLoopKeep Q isIp driver now tcp udp)
    (pull : ∀ {s s' : ifaceOn! lm R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {quiet : Bool} {dev : D},
      iface.InterfaceOf.pull_phase lm.mem tcp udp s set = ok (quiet, s', set') → Q s dev → Q s' dev)
    {start out : State} (run : ResumeRun driver now tcp udp isIp start out)
    (holds : Q start.ifaceState start.dev) : Q out.ifaceState out.dev :=
  keep.ends (keep.toEgressPhaseKeep.resume pull run holds)

/-- The whole loop, when a pull phase keeps `Q` too. -/
theorem loop (keep : EgressLoopKeep Q isIp driver now tcp udp)
    (pull : ∀ {s s' : ifaceOn! lm R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {quiet : Bool} {dev : D},
      iface.InterfaceOf.pull_phase lm.mem tcp udp s set = ok (quiet, s', set') → Q s dev → Q s' dev)
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    (holds : Q start.ifaceState start.dev) : Q out.ifaceState out.dev :=
  keep.ends (keep.toEgressPhaseKeep.loop pull run holds)

end EgressLoopKeep

end StackGlue.Poll
