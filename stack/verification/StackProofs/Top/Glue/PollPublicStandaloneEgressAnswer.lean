import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Iface.Quiet
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Effect.Stack.LastNow

/-! # What decides the answer of `poll_egress`

The answer does not count the sync and the pulls before the loop. The loop's
`changed` bit is settled by its first lower step and its first transport turn:
every later round starts with the bit set. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- What the first round after a lower step with no frame reads: whether TCP and
UDP ask for a turn. TCP is asked again only when it was due at the start of the
loop. -/
structure StandaloneEgressAsked (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start : State) (tick : U64) (due waits : Bool) : Prop where
  tcpAsked : ∃ first,
    sockets.tcp.TcpSockets.egress_due tcp start.sockets.tcp start.ifaceState.stack.last_now = ok first ∧
    (if first then sockets.tcp.TcpSockets.egress_due tcp { start.sockets.tcp with now := tick } tick
      else ok false) = ok due
  udpAsked : (if start.sockets.udp.udp.send_error.isNone then sockets.udp.UdpSockets.waiting udp start.sockets.udp
    else ok false) = ok waits

/-- The egress loop of `poll_egress` from `start` to `mid`, with the `changed` bit
it returned. -/
inductive StandaloneEgressLoop (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (start : State) : State → Bool → Prop where
  /-- Link or IP sent a frame. -/
  | lowerSent {stack : Stack R MB} {dev : D} {mid : State}
      (step : iface.egress.InterfaceOf.lower_step driver start.ifaceState.stack now start.dev =
        ok (.Sent, stack, dev)) :
      StandaloneEgressLoop driver now tcp udp isIp start mid true
  /-- The device took no frame, the loop ended at that step, and IP ended its overdue
  reassemblies. -/
  | lowerBlocked {stack : Stack R MB} {ip : StackEffect.StackIp R MB} {dev : D} {mid : State}
      (step : iface.egress.InterfaceOf.lower_step driver start.ifaceState.stack now start.dev =
        ok (.Full, stack, dev))
      (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) stack.ip stack.last_now = ok ip)
      (settled : EgressEnd.full.settle tcp { start with ifaceState := { start.ifaceState with stack := { stack with ip } }, dev } = ok mid) :
      StandaloneEgressLoop driver now tcp udp isIp start mid false
  /-- The lower layers sent nothing, no transport had anything due, and IP has no message to send now. -/
  | noWork {went : iface.Went} {stack : Stack R MB} {dev : D}
      (step : iface.egress.InterfaceOf.lower_step driver start.ifaceState.stack now start.dev = ok (went, stack, dev))
      (unsent : went = .Nothing ∨ went = .Retry)
      (asked : StandaloneEgressAsked tcp udp start stack.last_now false false)
      (rests : StackEffect.owesNow stack = false) :
      StandaloneEgressLoop driver now tcp udp isIp start
        { ifaceState := { start.ifaceState with stack }, dev
          sockets := { start.sockets with tcp := { start.sockets.tcp with now := stack.last_now } } } false
  /-- The same, but behind a message the link refused IP has one to send now: egress goes on. -/
  | nextMessage {went : iface.Went} {stack : Stack R MB} {dev : D} {mid : State}
      (step : iface.egress.InterfaceOf.lower_step driver start.ifaceState.stack now start.dev = ok (went, stack, dev))
      (unsent : went = .Nothing ∨ went = .Retry)
      (asked : StandaloneEgressAsked tcp udp start stack.last_now false false)
      (owes : StackEffect.owesNow stack = true) :
      StandaloneEgressLoop driver now tcp udp isIp start mid true
  /-- A transport took a turn and sent nothing: it had no unit ready, or the
  device took no frame. The loop ended at that turn. -/
  | turnUnsent {went turned : iface.Went} {stack : Stack R MB} {dev : D} {due waits : Bool} {last mid : State}
      {ended : EgressEnd}
      (step : iface.egress.InterfaceOf.lower_step driver start.ifaceState.stack now start.dev = ok (went, stack, dev))
      (unsent : went = .Nothing ∨ went = .Retry)
      (asked : StandaloneEgressAsked tcp udp start stack.last_now due waits) (some_ : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp { start.ifaceState with stack } now dev
        { start.sockets with tcp := { start.sockets.tcp with now := stack.last_now } } (due, waits) false =
          ok (turned, last.ifaceState, last.dev, last.sockets, false))
      (ends : turned = .Nothing ∧ StackEffect.goesOn udp last.ifaceState.stack last.sockets.udp.udp waits = ok false ∧
        ended = .quiet false ∨ turned = .Full ∧ ended = .full)
      (settled : ended.settle tcp last = ok mid) :
      StandaloneEgressLoop driver now tcp udp isIp start mid false
  /-- A transport sent a frame, or refused or put off a unit (`Retry`), or had nothing to send while
  IP has a message to send now or UDP still wants a poll now. -/
  | turnWorked {went turned : iface.Went} {stack : Stack R MB} {dev : D} {due waits marked : Bool}
      {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Socks} {mid : State}
      (step : iface.egress.InterfaceOf.lower_step driver start.ifaceState.stack now start.dev = ok (went, stack, dev))
      (unsent : went = .Nothing ∨ went = .Retry)
      (asked : StandaloneEgressAsked tcp udp start stack.last_now due waits) (some_ : (due || waits) = true)
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp { start.ifaceState with stack } now dev
        { start.sockets with tcp := { start.sockets.tcp with now := stack.last_now } } (due, waits) false =
          ok (turned, s', dev', set', marked))
      (worked : marked = true ∨ turned = .Retry ∨
        turned = .Nothing ∧ StackEffect.goesOn udp s'.stack set'.udp.udp waits = ok true) :
      StandaloneEgressLoop driver now tcp udp isIp start mid true

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp : Bool}

/-- A drain that starts with the bit set returns it set. -/
private theorem lower_drain_marked {s s' : Stack R MB} {dev dev' : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before s' dev' continues marked) (set_ : before = true) : marked = true := by
  induction run with
  | idle | retry | blocked => exact set_
  | sent _ _ ih => exact ih rfl

/-- `Sent` sets the bit of a TCP turn, and nothing clears it. -/
theorem tcp_run_sent {udpMay before after : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set before s' dev' set' after went) :
    (went = .Sent → after = true) ∧ (before = true → after = true) := by
  induction run with
  | stop notSent => exact ⟨fun h => (notSent h).elim, id⟩
  | sentIdle | sentYieldWake | sentYield => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | sentMoreWake _ _ _ _ _ _ ih | sentMore _ _ _ _ ih => exact ⟨fun _ => ih.2 rfl, fun _ => ih.2 rfl⟩

theorem udp_run_sent {tcpDue before after : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set before s' dev' set' after went) :
    (went = .Sent → after = true) ∧ (before = true → after = true) := by
  induction run with
  | stop notSent => exact ⟨fun h => (notSent h).elim, id⟩
  | sentYield => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | sentMore _ _ _ ih => exact ⟨fun _ => ih.2 rfl, fun _ => ih.2 rfl⟩

private theorem tcp_leg_marked {due udpMay before marked : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : (if due then iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay before
      else ok (.Nothing, s, dev, set, before)) = ok (went, s', dev', set', marked)) :
    (went = .Sent → marked = true) ∧ (before = true → marked = true) := by
  cases due with
  | false => cases Library.ok_inj run; exact ⟨nofun, id⟩
  | true =>
    obtain ⟨_, _, _, steps, _, _, rfl⟩ := tcp_turn_to_run run
    have := (tcp_run_sent steps).1
    exact ⟨fun h => by rw [this h, Bool.or_true], fun h => by rw [h, Bool.true_or]⟩

private theorem udp_leg_marked {may tcpDue before marked : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : (if may then iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue before
      else ok (.Nothing, s, dev, set, before)) = ok (went, s', dev', set', marked)) :
    (went = .Sent → marked = true) ∧ (before = true → marked = true) := by
  cases may with
  | false => cases Library.ok_inj run; exact ⟨nofun, id⟩
  | true =>
    obtain ⟨_, steps, rfl⟩ := udp_turn_to_run run
    have := (udp_run_sent steps).1
    exact ⟨fun h => by rw [this h, Bool.or_true], fun h => by rw [h, Bool.true_or]⟩

/-- A turn that answered `Sent` set the bit, and no turn clears it. -/
private theorem turn_marked {due waits before marked : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (due, waits) before =
      ok (went, s', dev', set', marked)) :
    (went = .Sent → marked = true) ∧ (before = true → marked = true) := by
  cases first : s.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    have one := tcp_leg_marked leg
    cases a with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact one
    | Nothing =>
      have two := udp_leg_marked (tcpDue := false) rest
      exact ⟨two.1, fun h => two.2 (one.2 h)⟩
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    have one := udp_leg_marked leg
    cases a with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact one
    | Nothing =>
      have two := tcp_leg_marked (udpMay := false) rest
      exact ⟨two.1, fun h => two.2 (one.2 h)⟩

/-- One round: no turn, a turn that ended the loop, or a turn that worked. -/
private theorem round_cases {tcpIdle before : Bool} {s : State} {result : EgressAdvance State}
    (run : egressRound isIp false tcpIdle driver now tcp udp s before = ok result) :
    ∃ due waits,
      (if tcpIdle then ok false else sockets.tcp.TcpSockets.egress_due tcp
        { s.sockets.tcp with now := s.ifaceState.stack.last_now } s.ifaceState.stack.last_now) = ok due ∧
      (if s.sockets.udp.udp.send_error.isNone then sockets.udp.UdpSockets.waiting udp s.sockets.udp
        else ok false) = ok waits ∧
      (((due || waits) = false ∧ result = .stop { s with sockets := { s.sockets with
          tcp := { s.sockets.tcp with now := s.ifaceState.stack.last_now } } }
            (before || StackEffect.owesNow s.ifaceState.stack) (.quiet (StackEffect.owesNow s.ifaceState.stack))) ∨
        ((due || waits) = true ∧ ∃ went s' dev' set' marked,
          iface.egress.InterfaceOf.turn isIp driver tcp udp s.ifaceState now s.dev
            { s.sockets with tcp := { s.sockets.tcp with now := s.ifaceState.stack.last_now } } (due, waits) before =
              ok (went, s', dev', set', marked) ∧
          ((∃ ended : EgressEnd, (went = .Nothing ∧ StackEffect.goesOn udp s'.stack set'.udp.udp waits = ok ended.resumes ∧
                ended = .quiet ended.resumes ∨ went = .Full ∧ ended = .full) ∧
              result = .stop ⟨s', dev', set'⟩ (marked || ended.resumes) ended) ∨
            ((went = .Sent ∨ went = .Retry) ∧
              ((∃ out, result = .next out true) ∨ ∃ out ended, result = .stop out true ended))))) := by
  unfold egressRound egressRoundBody at run
  rw [StackEffect.last_now_eq, Std.bind_ok] at run
  obtain ⟨due, readDue, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨udpState, waits⟩, readWaits, run⟩ := Library.bind_ok_inv run
  simp only [Bool.false_eq_true, ↓reduceIte] at readWaits
  obtain ⟨waiting, readAsked, eq⟩ := Library.bind_ok_inv readWaits
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj eq
  refine ⟨due, waiting, readDue, readAsked, ?_⟩
  simp only [uncurry_apply_pair] at run
  by_cases some_ : (due || waiting) = true
  · simp only [some_, ↓reduceIte] at run
    obtain ⟨⟨went, s', dev', set', marked⟩, turn, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    refine .inr ⟨some_, went, s', dev', set', marked, turn, ?_⟩
    cases went with
    | Nothing =>
      obtain ⟨_, goes, run⟩ := Library.bind_ok_inv run
      exact .inl ⟨.quiet _, .inl ⟨rfl, goes, rfl⟩, (Library.ok_inj run).symm⟩
    | Full => exact .inl ⟨.full, .inr ⟨rfl, rfl⟩, by rw [EgressEnd.resumes, Bool.or_false]; exact (Library.ok_inj run).symm⟩
    | Sent => exact .inr ⟨.inl rfl, .inl ⟨_, (Library.ok_inj run).symm⟩⟩
    | Retry =>
      refine .inr ⟨.inr rfl, ?_⟩
      obtain ⟨⟨lower, stack, nextDev⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases lower with
      | Nothing | Retry => exact .inr ⟨_, _, (Library.ok_inj run).symm⟩
      | Full =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact .inr ⟨_, _, (Library.ok_inj run).symm⟩
      | Sent =>
        obtain ⟨⟨continues, _, _, drained⟩, drain, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain rfl := lower_drain_marked (lower_drain_to_run drain) rfl
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases continues with
        | false => exact .inr ⟨_, _, (Library.ok_inj run).symm⟩
        | true => exact .inl ⟨_, (Library.ok_inj run).symm⟩
  · simp only [some_, Bool.false_eq_true, ↓reduceIte] at run
    exact .inl ⟨Bool.eq_false_iff.mpr some_, (Library.ok_inj run).symm⟩

private theorem until_marked {tcpIdle : Bool} {s out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp false tcpIdle driver now tcp udp) s before out changed ended)
    (set_ : before = true) : changed = true := by
  induction run with
  | stop done =>
    obtain ⟨_, _, _, _, ⟨_, eq⟩ | ⟨_, _, _, _, _, _, turn, ⟨_, _, eq⟩ | ⟨_, ⟨_, eq⟩ | ⟨_, _, eq⟩⟩⟩⟩ := round_cases done <;>
      cases eq
    · rw [set_, Bool.true_or]
    · rw [(turn_marked turn).2 set_, Bool.true_or]
    · rfl
  | next advanced _ ih =>
    obtain ⟨_, _, _, _, ⟨_, eq⟩ | ⟨_, _, _, _, _, _, _, ⟨_, _, eq⟩ | ⟨_, ⟨_, eq⟩ | ⟨_, _, eq⟩⟩⟩⟩ :=
      round_cases advanced <;> cases eq
    exact ih rfl

theorem standalone_egress_loop_of_run {start mid : State} {changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp false start mid false changed) :
    StandaloneEgressLoop driver now tcp udp isIp start mid changed := by
  obtain ⟨tcpIdle, first, _, choice, ⟨after, ended, phase, settled, rfl⟩, rest⟩ := run
  unfold EgressQueueChoice at choice
  simp only [Bool.false_eq_true, ↓reduceIte] at choice
  obtain ⟨_, clock, chosen⟩ := choice
  obtain rfl := Library.ok_inj clock
  -- The first lower step that sent no frame, with the rounds after it.
  have quiet : ∀ {went : iface.Went} {stack : Stack R MB} {dev : D},
      iface.egress.InterfaceOf.lower_step driver start.ifaceState.stack now start.dev = ok (went, stack, dev) →
      went = .Nothing ∨ went = .Retry →
      UntilRun (egressRound isIp false tcpIdle driver now tcp udp)
        { start with ifaceState := { start.ifaceState with stack }, dev } false after changed ended →
      StandaloneEgressLoop driver now tcp udp isIp start mid changed := by
    intro went stack dev step unsent turns
    have asked : ∀ {due waits : Bool},
        (if tcpIdle then ok false else sockets.tcp.TcpSockets.egress_due tcp
          { start.sockets.tcp with now := stack.last_now } stack.last_now) = ok due →
        (if start.sockets.udp.udp.send_error.isNone then sockets.udp.UdpSockets.waiting udp start.sockets.udp
          else ok false) = ok waits →
        StandaloneEgressAsked tcp udp start stack.last_now due waits := fun a b =>
      ⟨⟨_, chosen, by cases tcpIdle <;> simpa using a⟩, b⟩
    cases turns with
    | stop done =>
      obtain ⟨due, waits, a, b, ⟨none_, eq⟩ | ⟨some_, _, _, _, _, marked, turn, ⟨_, ends, eq⟩ | ⟨worked, work⟩⟩⟩ :=
        round_cases done
      · obtain ⟨rfl, rfl⟩ : due = false ∧ waits = false := by simpa using none_
        cases owes : StackEffect.owesNow stack with
        | true =>
          simp only [owes, Bool.or_true] at eq
          cases eq
          exact .nextMessage step unsent (asked a b) owes
        | false =>
          simp only [owes, Bool.or_false] at eq
          cases eq
          obtain rfl := Library.ok_inj settled
          obtain rfl : mid = _ := rest
          exact .noWork step unsent (asked a b) owes
      · cases eq
        cases resumed : ended.resumes with
        | true =>
          rw [Bool.or_true]
          exact .turnWorked step unsent (asked a b) some_ turn (.inr (.inr (ends.elim
            (fun ⟨none_, goes, _⟩ => ⟨none_, goes.trans (congrArg ok resumed)⟩)
            fun ⟨_, full⟩ => by rw [full] at resumed; cases resumed)))
        | false =>
          rw [Bool.or_false]
          simp only [resumed, Bool.false_eq_true, ↓reduceIte] at rest
          subst rest
          cases marked with
          | false => exact .turnUnsent step unsent (asked a b) some_ turn (by simpa only [resumed] using ends) settled
          | true => exact .turnWorked step unsent (asked a b) some_ turn (.inl rfl)
      · have set_ : changed = true := by
          rcases work with ⟨_, eq⟩ | ⟨_, _, eq⟩ <;> cases eq
          rfl
        subst set_
        exact .turnWorked step unsent (asked a b) some_ turn (worked.imp (turn_marked turn).1 .inl)
    | next advanced more =>
      obtain ⟨due, waits, a, b, ⟨_, eq⟩ | ⟨some_, _, _, _, _, marked, turn, ⟨_, _, eq⟩ | ⟨worked, work⟩⟩⟩ :=
        round_cases advanced
      · cases eq
      · cases eq
      · have set_ : changed = true := by
          rcases work with ⟨_, eq⟩ | ⟨_, _, eq⟩ <;> cases eq
          exact until_marked more rfl
        subst set_
        exact .turnWorked step unsent (asked a b) some_ turn (worked.imp (turn_marked turn).1 .inl)
  cases phase with
  | full lower ended =>
    obtain rfl : mid = _ := rest
    cases lower with
    | blocked step => exact .lowerBlocked step ended settled
    | sent step more => rw [lower_drain_marked more rfl]; exact .lowerSent step
  | ready lower turns =>
    cases lower with
    | idle step => exact quiet step (.inl rfl) turns
    | retry step => exact quiet step (.inr rfl) turns
    | sent step more => rw [until_marked turns (lower_drain_marked more rfl)]; exact .lowerSent step

/-- The sweep's bit: an arrival or a failed neighbour lookup changed a socket
since the last poll's end, or a TCP row was touched and TCP called a socket, a
report was handed up since the last sweep, or the sweep itself took a report
from the layer. The sweep clears the arrival bit. -/
theorem finish_egress_poll_answer {before after : Socks} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after)) :
    (∃ told, swept = (before.arrived_changed ||
          before.tcp.touched && (before.tcp.called || before.tcp.reported || told)) ∧
        (told = true ↔ before.tcp.touched = true ∧ before.tcp.pending = true ∧
          StackEffect.SweepHasReport tcp before.tcp)) ∧
      after.arrived_changed = false := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  cases touched : before.tcp.touched with
  | false =>
    simp only [touched, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨⟨false, by simp⟩, rfl⟩
  | true =>
    simp only [touched, ↓reduceIte] at run
    obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · rename_i pending
      obtain ⟨⟨told, _⟩, settle, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      refine ⟨⟨told, by simp [Bool.or_assoc], ?_⟩, rfl⟩
      simpa [pending, StackEffect.SweepHasReport] using StackEffect.tcpSockets_settle_pending_reported settle
    · rename_i pending
      cases Library.ok_inj run
      exact ⟨⟨false, by simp, by simp [pending]⟩, rfl⟩

/-- The public answer, from the loop's bit and the sweep's. -/
theorem StandaloneEgressRun.answer_eq {timestamp : time.Instant} {start entry mid out : State} {eff : time.Instant}
    {timed cfg : iface.InterfaceOf R MB} {synced : Socks} {changed swept : Bool} {answer : iface.PollResult}
    (run : StandaloneEgressRun driver tcp udp timestamp start eff timed cfg synced isIp entry mid changed swept
      answer out) :
    ∃ told, (told = true ↔ mid.sockets.tcp.touched = true ∧ mid.sockets.tcp.pending = true ∧
        StackEffect.SweepHasReport tcp mid.sockets.tcp) ∧
      answer = if changed || (mid.sockets.arrived_changed ||
          mid.sockets.tcp.touched && (mid.sockets.tcp.called || mid.sockets.tcp.reported || told))
        then .SocketStateChanged else .None := by
  have read := run.answer
  obtain ⟨⟨told, swept_, told_⟩, _⟩ := finish_egress_poll_answer run.sweep
  refine ⟨told, told_, ?_⟩
  rw [swept_] at read
  simp only [StackEffect.poll_result_of_eq] at read
  split at read <;> rename_i h <;> rw [← Library.ok_inj read]
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

#print axioms standalone_egress_loop_of_run
#print axioms finish_egress_poll_answer
#print axioms StandaloneEgressRun.answer_eq

end StackGlue.Poll
