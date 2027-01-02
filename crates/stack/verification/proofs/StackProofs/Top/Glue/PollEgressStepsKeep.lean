import StackProofs.Top.Glue.PollBetween
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollUdpTurn

/-! # What every step of the egress loop keeps, the loop keeps

`TurnStepsKeep Q`: a TCP step and a UDP step each keep `Q` of the interface and the device, and so does a turn of the
transports. `EgressStepsKeep Q`: a lower step keeps it too, and what is done around the transports' turn
between two frames. The rest of a phase moves only the sockets, but for its
start, where what IP owes the host itself is delivered: `EgressLoopKeep Q` has that step too.
Between two phases, a pull phase keeps `Q`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

structure TurnStepsKeep (Q : ifaceOn! lm im → D → Prop) (driver : device.Device D) (now : fictionet_core.Time)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop where
  tcp_step : ∀ {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks} {went : iface.Went},
    iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set') →
      Q s dev → Q s' dev'
  udp_step : ∀ {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks} {went : iface.Went},
    iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set') →
      Q s dev → Q s' dev'

structure EgressStepsKeep (Q : ifaceOn! lm im → D → Prop) (driver : device.Device D) (now : fictionet_core.Time)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop
    extends TurnStepsKeep Q driver now tcp udp where
  lower_step : ∀ {s : ifaceOn! lm im} {stack : stackOn! lm im} {dev dev' : D} {went : iface.Went},
    iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s.stack now dev = ok (went, stack, dev') →
      Q s dev → Q { s with stack } dev'
  clocks : ∀ {s start : State}, BetweenClocked s start → Q s.ifaceState s.dev → Q start.ifaceState start.dev
  between : ∀ {s : State}, Q s.ifaceState s.dev → Q s.gaveBetween.ifaceState s.dev

/-- What the ends of a phase do keeps `Q` too: at its head what IP owes the host itself is settled, and at its end a
lookup put off may take its place and the lookups have their turn. -/
structure EgressLoopKeep (Q : ifaceOn! lm im → D → Prop) (driver : device.Device D)
    (now : fictionet_core.Time) (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop
    extends EgressStepsKeep Q driver now tcp udp where
  settle : ∀ {s : ifaceOn! lm im} {stack : stackOn! lm im} {dev : D} {set set' : Socks},
    StackEffect.Tx.SettlesInside (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) s.stack set stack set' →
      Q s dev → Q { s with stack } dev
  place : ∀ {s : ifaceOn! lm im} {stack : stackOn! lm im} {dev : D}, StackEffect.Tx.PlaceTaken s.stack stack → Q s dev →
    Q { s with stack } dev
  lookups : ∀ {s s' : ifaceOn! lm im} {dev : D}, LookupsTold s s' → Q s dev → Q s' dev

variable {Q : ifaceOn! lm im → D → Prop} {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : fictionet_core.Time}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

namespace TurnStepsKeep

theorem tcpTurn (keep : TurnStepsKeep Q driver now tcp udp) {s s' : ifaceOn! lm im}
    {dev dev' : D} {set set' : Socks} {udpMay before changed : Bool} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s now dev set udpMay before =
      ok (went, s', dev', set', changed)) (holds : Q s dev) : Q s' dev' := by
  obtain ⟨_, _, _, run, -⟩ := tcp_turn_to_run ran
  generalize false = sent at run
  clear ran
  induction run with
  | stop _ step | sentIdle step | sentYield step => exact keep.tcp_step step holds
  | sentMore step _ _ _ _ ih => exact ih (keep.tcp_step step holds)

theorem udpTurn (keep : TurnStepsKeep Q driver now tcp udp) {s s' : ifaceOn! lm im}
    {dev dev' : D} {set set' : Socks} {tcpDue before changed : Bool} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp s now dev set tcpDue before =
      ok (went, s', dev', set', changed)) (holds : Q s dev) : Q s' dev' := by
  obtain ⟨_, run, -⟩ := udp_turn_to_run ran
  generalize false = sent at run
  clear ran
  induction run with
  | stop _ step | sentYield step => exact keep.udp_step step holds
  | sentMore step _ _ ih => exact ih (keep.udp_step step holds)

theorem turn (keep : TurnStepsKeep Q driver now tcp udp) {s s' : ifaceOn! lm im}
    {dev dev' : D} {set set' : Socks} {one tcpDue udpMay before changed : Bool} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.turn isIp one lm.mem im.mem driver tcp udp s now dev set (tcpDue, udpMay) before =
      ok (went, s', dev', set', changed)) (holds : Q s dev) : Q s' dev' :=
  turn_keeps (Holds := fun s : State => Q s.ifaceState s.dev) (s := ⟨s, dev, set⟩) (out := ⟨s', dev', set'⟩)
    (fun holds ran => keep.tcpTurn ran holds) (fun holds ran => keep.udpTurn ran holds) holds ran

end TurnStepsKeep

namespace EgressStepsKeep

theorem lower (keep : EgressStepsKeep Q driver now tcp udp) {s out : State} {went : iface.Went}
    (ran : lowerFrame driver now s = ok (went, out)) (holds : Q s.ifaceState s.dev) : Q out.ifaceState out.dev := by
  obtain ⟨⟨_, _, _⟩, step, same⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj same
  exact keep.lower_step step holds

theorem transports (keep : EgressStepsKeep Q driver now tcp udp) {s out : State} {went : iface.Went}
    (ran : transportsFirst isIp driver now tcp udp s = ok (went, out)) (holds : Q s.ifaceState s.dev) :
    Q out.ifaceState out.dev := by
  unfold transportsFirst at ran
  split at ran
  · exact between_keeps (Holds := fun s => Q s.ifaceState s.dev) (Turn := fun s => Q s.ifaceState s.dev) ran holds
      (keep.clocks · holds) (fun holds _ turned => keep.turn turned holds) keep.between id
  · cases Library.ok_inj ran; exact holds

theorem step (keep : EgressStepsKeep Q driver now tcp udp) {s out : State} {went : iface.Went}
    (ran : drainStep isIp driver now tcp udp s = ok (went, out)) (holds : Q s.ifaceState s.dev) : Q out.ifaceState out.dev := by
  obtain ⟨⟨gave, _⟩, first, ran⟩ := Library.bind_ok_inv ran
  have holds := keep.transports first holds
  cases gave with
  | Nothing => exact keep.lower ran holds
  | _ => cases Library.ok_inj ran; exact holds

theorem drain (keep : EgressStepsKeep Q driver now tcp udp) {s out : State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp driver now tcp udp s before went out changed) :
    Q s.ifaceState s.dev → Q out.ifaceState out.dev := by
  induction run with
  | idle ran | stop ran => exact keep.step ran
  | dropped ran _ _ ih | sent ran _ ih => exact ih ∘ keep.step ran

abbrev reached : EgressAdvance State → State
  | .next state _ | .stop state _ _ => state

theorem round (keep : EgressStepsKeep Q driver now tcp udp) {start : State} {before : Bool}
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
  cases went <;> (cases Library.ok_inj ran; exact holds)

theorem rounds (keep : EgressStepsKeep Q driver now tcp udp) {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed ended)
    (holds : Q start.ifaceState start.dev) : Q out.ifaceState out.dev := by
  induction run with
  | stop done => exact keep.round done holds
  | next advanced _ ih => exact ih (keep.round advanced holds)

theorem blocked (keep : EgressStepsKeep Q driver now tcp udp) {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed ended) :
    Q start.ifaceState start.dev → Q out.ifaceState out.dev :=
  run.keeps (Rel := fun a b => Q a.ifaceState a.dev → Q b.ifaceState b.dev) (fun first rest => rest ∘ first) keep.drain
    keep.rounds

end EgressStepsKeep

namespace EgressLoopKeep

theorem ends (keep : EgressLoopKeep Q driver now tcp udp) :
    SettleKeeps tcp udp fun s : State => Q s.ifaceState s.dev where
  place := keep.place
  lookups turn holds := turn.dev ▸ keep.lookups turn.iface holds
  textWaits _ := id
  runTimers _ := id

/-- What a phase does last. -/
theorem settled (keep : EgressLoopKeep Q driver now tcp udp) {s out : State} {ended : EgressEnd} {marked : Bool}
    {answer : Bool × Bool} (run : ended.settle tcp udp s marked = ok (answer, out)) :
    Q s.ifaceState s.dev → Q out.ifaceState out.dev := EgressEnd.settle_keeps keep.ends run

theorem phase (keep : EgressLoopKeep Q driver now tcp udp) {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (holds : Q start.ifaceState start.dev) : Q out.ifaceState out.dev := by
  obtain ⟨_, _, _, _, ⟨call⟩, run, ended⟩ := run
  have holds := keep.settle (.of_due call) holds
  exact keep.settled ended (keep.blocked run holds)

section Loop

variable (keep : EgressLoopKeep Q driver now tcp udp)
  (pull : ∀ {s s' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {quiet : Bool} {dev : D},
    iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s set = ok (quiet, s', set') → Q s dev → Q s' dev)
include keep pull

/-- The phases taken again, when a pull phase keeps `Q` too. -/
theorem resume {start out : State} (run : ResumeRun driver now tcp udp isIp start out) :
    Q start.ifaceState start.dev → Q out.ifaceState out.dev :=
  run.keeps (Rel := fun a b => Q a.ifaceState a.dev → Q b.ifaceState b.dev) (fun first rest => rest ∘ first) pull keep.phase

/-- The whole loop. -/
theorem loop {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    Q start.begun.ifaceState start.dev → Q out.ifaceState out.dev :=
  run.keeps (Rel := fun a b => Q a.ifaceState a.dev → Q b.ifaceState b.dev) (fun first rest => rest ∘ first) pull keep.phase

end Loop

end EgressLoopKeep

end StackGlue.Poll
