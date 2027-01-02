import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.PollBetween
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollUdpTurn

/-! # What each step of an egress loop keeps, the loop keeps

The one walk of the loop for a fact about its states. `Here` holds between any two steps, `Below` where Link and IP send,
and `Turn` where a transport may go next: between two of their frames, after a drain of Link and IP that goes on, and after a
transport's step. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- `Here` and `Turn` hold after each native step of an egress loop when they hold before it. -/
structure EgressKept (driver : device.Device D) (now : fictionet_core.Time) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (isIp : Bool) (Here Below Turn : State → Prop) : Prop where
  lower : ∀ {s : State} {went stack dev}, Below s →
    iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s.ifaceState.stack now s.dev = ok (went, stack, dev) →
    Below ⟨{ s.ifaceState with stack }, dev, s.sockets⟩
  /-- Before the transports' turn between two frames, -/
  clocks : ∀ {s start : State}, Below s → BetweenClocked s start → Turn start
  /-- and after it. -/
  between : ∀ {s : State}, Turn s → Below s.gaveBetween
  /-- After a drain that goes on. -/
  drained : ∀ {s out : State} {marked changed}, Below s →
    LowerDrain isIp driver now tcp udp s marked .Nothing out changed → Below out → Turn out
  /-- What IP owes the host itself, at the head of a phase. -/
  settles : ∀ {s settled : State}, Here s → PhaseSettles tcp udp s settled → Below settled
  here : ∀ {s}, Below s → Here s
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
  /-- A transport whose turn gave a packet says so. -/
  pullPhase : ∀ {s : State} {quiet face set}, Here s →
    iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s.ifaceState s.sockets = ok (quiet, face, set) → Here ⟨face, s.dev, set⟩
  /-- What the end of a phase does. -/
  ends : ∀ {s out : State} {ended : EgressEnd} {marked : Bool} {answer}, Here s →
    ended.settle tcp udp s marked = ok (answer, out) → Here out

namespace EgressKept

variable {Here Below Turn : EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Prop}
  (kept : EgressKept driver now tcp udp isIp Here Below Turn)

include kept

private theorem tcp_turn {s out : State} {may before after : Bool} {went : iface.Went} (at_ : Turn s)
    (run : iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets may before =
      ok (went, out.ifaceState, out.dev, out.sockets, after)) : Turn out := by
  have turns {i j : ifaceOn! lm im} {x y : D} {m n : Socks} {sent fin : Bool} {w : iface.Went}
      (run : TcpTurnRun isIp driver tcp udp now may i x m sent j y n fin w) : Turn ⟨i, x, m⟩ → Turn ⟨j, y, n⟩ := by
    induction run with
    | @stop _ s' _ d' _ set' _ _ _ step =>
      exact fun at_ => kept.tcpStep (out := ⟨s', d', set'⟩) at_ step
    | @sentIdle _ s' _ d' _ set' _ _ step | @sentYield _ s' _ d' _ set' _ _ step =>
      exact fun at_ => kept.facade (kept.tcpStep (out := ⟨s', d', set'⟩) at_ step) rfl rfl
    | @sentMore _ mid _ _ d _ _ set _ _ _ _ _ step _ _ _ _ ih =>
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
  obtain ⟨_, _, _⟩ := out
  obtain ⟨_, ran, _⟩ := udp_turn_to_run run
  exact turns ran at_

private theorem turn {s out : State} {one due waits before after : Bool} {went : iface.Went} (at_ : Turn s)
    (run : iface.egress.InterfaceOf.turn isIp one lm.mem im.mem driver tcp udp s.ifaceState now s.dev s.sockets (due, waits)
      before = ok (went, out.ifaceState, out.dev, out.sockets, after)) : Turn out :=
  turn_keeps kept.tcp_turn kept.udp_turn at_ run

private theorem drain {s out : State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp driver now tcp udp s before went out changed) : Below s → Below out :=
  run.keeps (Rel := fun a b => Below a → Below b) (fun first rest => rest ∘ first)
    (fun ran at_ => by
      obtain ⟨⟨_, _, _⟩, step, same⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj same
      exact kept.lower at_ step)
    fun ran at_ => between_keeps ran at_ (kept.clocks at_) (fun at_ _ => kept.turn at_) kept.between kept.below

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
    | Full | Nothing | Retry => cases Library.ok_inj run; exact kept.here (kept.below after)
  · cases Library.ok_inj run; exact kept.here (kept.below clocked)

private theorem phase {s out : State} {before changed resume : Bool} (at_ : Here s)
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle s before out changed resume) : Here out := by
  have rounds {a b : State} {x y : Bool} {z : EgressEnd}
      (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a x b y z) : Turn a → Here b := by
    induction run with
    | stop ran => exact fun at_ => kept.round at_ ran
    | next ran _ ih => exact fun at_ => ih (kept.round at_ ran)
  obtain ⟨_, _, _, _, settles, run, ends⟩ := run
  have at_ := kept.settles at_ settles
  refine kept.ends ?_ ends
  cases run with
  | full lower | again lower => exact kept.here (kept.drain lower at_)
  | ready lower turns => exact rounds turns (kept.drained at_ lower (kept.drain lower at_))

/-- **The whole egress loop**, with the drain it starts with and the phases it resumes. -/
theorem loop {s out : State} {before changed : Bool} (at_ : Here s.begun)
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty s out before changed) : Here out :=
  run.keeps (Rel := fun a b => Here a → Here b) (fun first rest at_ => rest (first at_))
    (fun pulled at_ => kept.pullPhase at_ pulled) (fun ran at_ => kept.phase at_ ran) at_

end EgressKept

/-- A step of either transport keeps what `Kept` says of UDP's table, on either medium. -/
structure UdpStepsKeep (driver : device.Device D) (now : fictionet_core.Time) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (Kept : sockets.udp.UdpSockets UM UE U P Rows Addr → Prop) : Prop where
  tcpStep : ∀ {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks} {went : iface.Went}, Kept set.udp →
    iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set') → Kept set'.udp
  udpStep : ∀ {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks} {went : iface.Went}, Kept set.udp →
    iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set') → Kept set'.udp

/-- What says something of UDP's table alone needs only the steps of the transports, what stays inside the host, and the pulls. -/
theorem EgressKept.of_udp {Kept : sockets.udp.UdpSockets UM UE U P Rows Addr → Prop}
    (steps : UdpStepsKeep (lm := lm) (im := im) driver now tcp udp Kept)
    (settles : ∀ {s settled : State}, Kept s.sockets.udp → PhaseSettles tcp udp s settled → Kept settled.sockets.udp)
    (told : ∀ {set set' : Socks}, Kept set.udp →
      sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp set = ok set' → Kept set'.udp)
    (pull : ∀ {s s' : ifaceOn! lm im} {set set' : Socks} {quiet : Bool}, Kept set.udp →
      iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s set = ok (quiet, s', set') → Kept set'.udp) :
    EgressKept (lm := lm) (im := im) driver now tcp udp isIp (fun s => Kept s.sockets.udp) (fun s => Kept s.sockets.udp) (fun s => Kept s.sockets.udp) where
  lower kept _ := kept
  clocks kept clocked := by cases clocked; exact kept
  between := id
  drained _ _ kept := kept
  settles := settles
  here := id
  below := id
  tcpStep := steps.tcpStep
  udpStep := steps.udpStep
  facade kept _ _ := kept
  pullPhase := pull
  ends kept run := by
    let Here (s : State) : Prop := Kept s.sockets.udp
    have lookups {a b : State} (turn : LookupsTurn tcp udp a b) (kept : Here a) : Here b := by
      cases turn with
      | turn => exact kept
      | told _ _ _ above => exact told kept above
    exact EgressEnd.settle_keeps (Holds := Here) {
      place := fun _ => id
      lookups
      textWaits := fun _ => id
      runTimers := fun _ => id } run kept

end StackGlue.Poll
