import Library
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.Memory
import StackProofs.Top.Glue.LowerDrain
import FictionetStack.Groups.iface_egress_InterfaceOf_between

/-! # The transports' turn between two frames of the layers below

Every clock is set to the poll's, IP drops what it can't send any more (`BetweenClocked`), and the transports have a turn of
one packet. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- What is done before the turn. -/
inductive BetweenClocked (s : State) : State → Prop
  | mk {link host settled}
      (linked : fictionet_layer_link.Link.advance lm.mem s.ifaceState.stack.link s.ifaceState.stack.last_now = ok link)
      (clocked : fictionet_layer_ip.Host.set_now (ipMem im) s.ifaceState.stack.ip.host s.ifaceState.stack.last_now = ok host)
      (settles : fictionet_layer_ip.Host.settle_owed (ipMem im) host s.ifaceState.stack.last_now = ok settled) :
      BetweenClocked s { s with
        ifaceState.stack := { s.ifaceState.stack with link, ip := { s.ifaceState.stack.ip with host := settled } }
        sockets.tcp.now := s.ifaceState.stack.last_now }

/-- It has one end. -/
theorem BetweenClocked.one {s start start' : State} (x : BetweenClocked s start) (y : BetweenClocked s start') :
    start = start' := by
  obtain ⟨linked, ticks, drops⟩ := x
  obtain ⟨linked', ticks', drops'⟩ := y
  cases Library.ok_inj (linked.symm.trans linked')
  cases Library.ok_inj (ticks.symm.trans ticks')
  cases Library.ok_inj (drops.symm.trans drops')
  rfl

/-- `clock_below` does just that. -/
theorem between_clocked_iff {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {s : State}
    {face set} : iface.egress.InterfaceOf.clock_below lm.mem im.mem tcp udp s.ifaceState s.sockets = ok (face, set) ↔
      BetweenClocked s ⟨face, s.dev, set⟩ := by
  constructor
  · intro ran
    unfold iface.egress.InterfaceOf.clock_below at ran
    rw [StackEffect.last_now_eq, Std.bind_ok] at ran
    obtain ⟨_, linked, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, clocked, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, settles, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .mk linked clocked settles
  · rintro ⟨linked, clocked, settles⟩
    unfold iface.egress.InterfaceOf.clock_below
    simp only [StackEffect.last_now_eq, linked, clocked, settles, Std.bind_ok]

/-- A frame of the layers below has the next turn. -/
abbrev EgressState.gaveBetween (s : State) : State := { s with ifaceState.stack.own_last := false }

variable {isIp : Bool} {driver : device.Device D} {now : fictionet_core.Time} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- Whether TCP is due and whether a datagram waits. -/
def transportsAsk (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : State) :
    Result (Bool × Bool) := do
  let due ← sockets.tcp.TcpSockets.egress_due tcp s.sockets.tcp s.ifaceState.stack.last_now
  let waits ← if core.option.Option.is_none s.sockets.udp.udp.send_error then
    sockets.udp.UdpSockets.waiting udp s.sockets.udp
  else ok false
  ok (due, waits)

theorem transports_ask {s : State} {due waits : Bool} : transportsAsk tcp udp s = ok (due, waits) ↔
    sockets.tcp.TcpSockets.egress_due tcp s.sockets.tcp s.ifaceState.stack.last_now = ok due ∧
      (if core.option.Option.is_none s.sockets.udp.udp.send_error then
        sockets.udp.UdpSockets.waiting udp s.sockets.udp else ok false) = ok waits := by
  simp only [transportsAsk, Library.bind_eq_ok, ok.injEq, Prod.mk.injEq]
  grind

/-- TCP's table has the stack's clock, and TCP is asked (`due`) only where the deadline it saved is over. -/
def EgressState.AsksTcp (s : State) (due : Bool) : Prop :=
  s.sockets.tcp.now = s.ifaceState.stack.last_now ∧
    (due = true → s.sockets.tcp.due_at.val ≤ s.ifaceState.stack.last_now.val)

/-- What was read before the clocks were set holds after. -/
theorem BetweenClocked.asks_tcp {s start : State} {due : Bool × Bool} (clocked : BetweenClocked s start)
    (asks : transportsAsk tcp udp s = ok due) : start.AsksTcp due.1 := by
  have asked := Library.ok_inj (transports_ask.mp asks).1
  cases clocked
  exact ⟨rfl, fun is => of_decide_eq_true (asked.trans is)⟩

/-- The two ends of `betweenFrames`: nothing is done where nothing is due or the host has given itself enough, and else the
transports have their turn. -/
inductive BetweenRan (isIp : Bool) (driver : device.Device D) (now : fictionet_core.Time) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : State) : iface.Went → State → Prop
  | still {due} (asks : transportsAsk tcp udp s = ok due)
      (none_ : (due.1 || due.2) = true → iface.egress.LOCAL_TURN_LIMIT ≤ s.ifaceState.local_turns) :
      BetweenRan isIp driver now tcp udp s .Nothing s
  | turn {due start mid gave sent} (asks : transportsAsk tcp udp s = ok due) (some_ : (due.1 || due.2) = true)
      (left : ¬ iface.egress.LOCAL_TURN_LIMIT ≤ s.ifaceState.local_turns) (clocked : BetweenClocked s start)
      (turned : iface.egress.InterfaceOf.turn isIp true lm.mem im.mem driver tcp udp start.ifaceState now start.dev start.sockets
        due false = ok (gave, mid.ifaceState, mid.dev, mid.sockets, sent)) :
      BetweenRan isIp driver now tcp udp s (if sent then .Sent else gave) (if sent then mid.gaveBetween else mid)

theorem between_ran {s out : State} {went : iface.Went} :
    betweenFrames isIp driver now tcp udp s = ok (went, out) ↔ BetweenRan isIp driver now tcp udp s went out := by
  unfold betweenFrames iface.egress.InterfaceOf.between
  rw [StackEffect.last_now_eq, Std.bind_ok]
  refine ⟨fun ran => ?_, fun ran => ?_⟩
  · obtain ⟨⟨_, _, _, _⟩, inner, same⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj same
    obtain ⟨tcpDue, due, ran⟩ := Library.bind_ok_inv inner
    obtain ⟨waiting, waits, ran⟩ := Library.bind_ok_inv ran
    have asks : transportsAsk tcp udp s = ok (tcpDue, waiting) := transports_ask.mpr ⟨due, waits⟩
    split at ran
    · split at ran
      · cases Library.ok_inj ran; exact .still asks fun _ => ‹_›
      obtain ⟨⟨_, _⟩, clocked, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, face, dev, set, sent⟩, turned, ran⟩ := Library.bind_ok_inv ran
      have run := BetweenRan.turn (mid := ⟨face, dev, set⟩) asks ‹_› ‹_› (between_clocked_iff.mp clocked) turned
      cases sent <;> (cases Library.ok_inj ran; exact run)
    · cases Library.ok_inj ran; exact .still asks fun some_ => absurd some_ ‹_›
  · cases ran with
    | still asks none_ =>
      obtain ⟨due, waits⟩ := transports_ask.mp asks
      rw [due, Std.bind_ok]
      dsimp only
      rw [waits, Std.bind_ok]
      split
      · rw [ite_eq_left (none_ ‹_›)]; exact Std.bind_ok ..
      · exact Std.bind_ok ..
    | @turn _ _ _ _ sent asks some_ left clocked turned =>
      obtain ⟨due, waits⟩ := transports_ask.mp asks
      rename_i start _ _
      obtain ⟨face, dev, set⟩ := start
      obtain rfl : dev = s.dev := by cases clocked; rfl
      rw [due, Std.bind_ok]
      dsimp only
      rw [waits, Std.bind_ok, ite_eq_left some_, ite_eq_right left, between_clocked_iff.mpr clocked, Std.bind_ok]
      simp only [uncurry_apply_pair, turned, Std.bind_ok]
      cases sent <;> simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]

/-- `Holds` is kept by the transports' turn between two frames, where the clocks lead to a state in which a transport may go
(`Turn`), each turn keeps that, and `Holds` follows from it. -/
theorem between_keeps {Holds Turn : State → Prop} {s out : State} {went : iface.Went}
    (ran : betweenFrames isIp driver now tcp udp s = ok (went, out)) (holds : Holds s)
    (clocks : ∀ {start}, BetweenClocked s start → Turn start)
    (turn : ∀ {start mid : State} {due waits before after gave}, Turn start → start.AsksTcp due →
      iface.egress.InterfaceOf.turn isIp true lm.mem im.mem driver tcp udp start.ifaceState now start.dev start.sockets
        (due, waits) before = ok (gave, mid.ifaceState, mid.dev, mid.sockets, after) → Turn mid)
    (ends : ∀ {mid : State}, Turn mid → Holds mid.gaveBetween) (still : ∀ {mid : State}, Turn mid → Holds mid) : Holds out := by
  cases between_ran.mp ran with
  | still => exact holds
  | @turn _ _ _ _ sent asks _ _ clocked turned =>
    have after := turn (clocks clocked) (clocked.asks_tcp asks) turned
    cases sent
    · exact still after
    · exact ends after

end StackGlue.Poll
