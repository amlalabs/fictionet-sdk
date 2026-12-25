import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingState

/-! # The native calls of one egress loop while cold wildcards wait for a lookup

Native `egress_loop` drains the lower layers, runs rounds until one stops, and
when that round asks to resume it pulls UDP and starts again. When the device
took no frame, it ends with TCP's call that lets held text wait.
`ColdWildcardResolvingCalls` lists those calls in order. Each entry holds the
state and the history before and after its call, what the call added to every
log, and the reports UDP handed up during it.

What a round and a pull did is given by `Round` and `Pull`, so this file does
not open either call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

/-- Where the native egress loop is. The Boolean is its `changed` bit. -/
inductive EgressLoopAt where
  /-- About to drain the lower layers, at the start or after a resume. -/
  | drain (changed : Bool)
  /-- The drain let the scheduler go on: about to run a round. -/
  | turns (changed : Bool)
  /-- A round asked to resume: about to pull UDP. -/
  | pull
  /-- The device took no frame: about to let the text TCP holds back wait. -/
  | full
  /-- The loop returned. -/
  | ended

/-- A round stops with the device full, asks to resume or ends the loop. -/
def EgressLoopAt.afterStop : EgressEnd → EgressLoopAt
  | .full => .full
  | .quiet resume => if resume then .pull else .ended

section Seen

variable (R MB : Usize) (D TM UM TE UE B G C O U P Rows Addr : Type)

/-- One native call with the state and the history on both sides of it. -/
structure ColdWildcardResolvingSeen where
  place : EgressLoopAt
  start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr
  history : ColdWildcardResolvingHistory
  next : EgressLoopAt
  out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr
  final : ColdWildcardResolvingHistory
  added : ColdWildcardEgressEvents
  lookupAdded : List ColdWildcardLookupEvent
  /-- What UDP handed up during the call, in order. -/
  reports : List Ab

end Seen

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Seen" => ColdWildcardResolvingSeen R MB D TM UM TE UE B G C O U P Rows Addr

/-- What the calls added to the three event logs, in order. -/
def coldWildcardResolvingAdded : List Seen → ColdWildcardEgressEvents
  | [] => .empty
  | seen :: rest => seen.added.append (coldWildcardResolvingAdded rest)

/-- The native call of an entry. `Round` and `Pull` say what the scheduler round
and the pull before a resume did to the history, and what they reported. -/
inductive ColdWildcardResolvingCall
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool)
    (Round : Bool → State → Bool → ColdWildcardResolvingHistory → EgressAdvance State →
      ColdWildcardResolvingHistory → List Ab → Prop)
    (Pull : State → ColdWildcardResolvingHistory → Sockets → ColdWildcardResolvingHistory → List Ab → Prop) :
    Seen → Prop where
  /-- A lower drain after which the scheduler goes on. It writes the stack and the device.
  The sockets and the history are the ones before it. -/
  | drain {start : State} {history : ColdWildcardResolvingHistory} {stack : Stack R MB} {dev : D}
      {before changed : Bool}
      (run : LowerDrain driver now start.ifaceState.stack start.dev before stack dev true changed) :
      ColdWildcardResolvingCall driver now tcp udp isIp udpEmpty tcpIdle Round Pull
        { place := .drain before, start, history, next := .turns changed
          out := { start with ifaceState := { start.ifaceState with stack }, dev }
          final := history, added := .empty, lookupAdded := [], reports := [] }
  /-- A lower drain that found the device full, and the end of the overdue reassemblies after
  it. -/
  | full {start : State} {history : ColdWildcardResolvingHistory} {stack : Stack R MB}
      {ip : StackEffect.StackIp R MB} {dev : D} {before changed : Bool}
      (run : LowerDrain driver now start.ifaceState.stack start.dev before stack dev false changed)
      (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) stack.ip stack.last_now = ok ip) :
      ColdWildcardResolvingCall driver now tcp udp isIp udpEmpty tcpIdle Round Pull
        { place := .drain before, start, history, next := .full
          out := { start with ifaceState := { start.ifaceState with stack := { stack with ip } }, dev }
          final := history, added := .empty, lookupAdded := [], reports := [] }
  /-- A round after which the scheduler goes on. -/
  | next {start mid : State} {history final : ColdWildcardResolvingHistory} {before changed : Bool}
      {added : ColdWildcardEgressEvents} {lookupAdded : List ColdWildcardLookupEvent} {reports : List Ab}
      (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok (.next mid changed))
      (round : Round tcpIdle start before history (.next mid changed) final reports) :
      ColdWildcardResolvingCall driver now tcp udp isIp udpEmpty tcpIdle Round Pull
        { place := .turns before, start, history, next := .turns changed, out := mid, final, added, lookupAdded, reports }
  /-- The round that stops the scheduler, with how it ended. -/
  | stop {start out : State} {history final : ColdWildcardResolvingHistory} {before changed : Bool} {ended : EgressEnd}
      {added : ColdWildcardEgressEvents} {lookupAdded : List ColdWildcardLookupEvent} {reports : List Ab}
      (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok (.stop out changed ended))
      (round : Round tcpIdle start before history (.stop out changed ended) final reports) :
      ColdWildcardResolvingCall driver now tcp udp isIp udpEmpty tcpIdle Round Pull
        { place := .turns before, start, history, next := .afterStop ended, out, final, added, lookupAdded, reports }
  /-- With the device full, the text TCP holds back waits from the clock of the stack. The history is the one
  before the call. -/
  | textWaits {start out : State} {history : ColdWildcardResolvingHistory}
      (run : EgressEnd.full.settle tcp start = ok out) :
      ColdWildcardResolvingCall driver now tcp udp isIp udpEmpty tcpIdle Round Pull
        { place := .full, start, history, next := .ended, out, final := history, added := .empty, lookupAdded := []
          reports := [] }
  /-- The pull before a resume. The next phase starts with `changed` set. -/
  | pull {start : State} {set : Sockets} {history final : ColdWildcardResolvingHistory}
      {added : ColdWildcardEgressEvents} {lookupAdded : List ColdWildcardLookupEvent} {reports : List Ab}
      (run : udpPulled udp start = ok set) (pull : Pull start history set final reports) :
      ColdWildcardResolvingCall driver now tcp udp isIp udpEmpty tcpIdle Round Pull
        { place := .pull, start, history, next := .drain true, out := { start with sockets := set }, final, added
          lookupAdded, reports }

/-- What holds where a call returned. `turnReady` is there only when the
scheduler goes on to a round. -/
structure ColdWildcardResolvingSeen.Reached (seen : Seen)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (ready turnReady : State → Prop) : Prop where
  ready : ready seen.out
  turnReady : ∀ changed, seen.next = .turns changed → turnReady seen.out
  at_ : seen.final.At udp c₀ facts₀ n seen.out.sockets
  events : seen.final.base.events = seen.history.base.events.append seen.added
  log : seen.final.log = seen.history.log ++ seen.lookupAdded

/-- The calls from one place in the native loop to a later one. Each call starts
at the state and the history the one before it left. -/
inductive ColdWildcardResolvingCalls
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (ready turnReady : State → Prop)
    (Round : Bool → State → Bool → ColdWildcardResolvingHistory → EgressAdvance State →
      ColdWildcardResolvingHistory → List Ab → Prop)
    (Pull : State → ColdWildcardResolvingHistory → Sockets → ColdWildcardResolvingHistory → List Ab → Prop) :
    EgressLoopAt → State → ColdWildcardResolvingHistory → List Seen →
      EgressLoopAt → State → ColdWildcardResolvingHistory → Prop where
  | done (place : EgressLoopAt) (state : State) (history : ColdWildcardResolvingHistory) :
      ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
        place state history [] place state history
  | step {seen : Seen} {rest : List Seen} {last : EgressLoopAt} {out : State} {final : ColdWildcardResolvingHistory}
      (call : ColdWildcardResolvingCall driver now tcp udp isIp udpEmpty tcpIdle Round Pull seen)
      (reached : seen.Reached udp c₀ facts₀ n ready turnReady)
      (tail : ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
        seen.next seen.out seen.final rest last out final) :
      ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
        seen.place seen.start seen.history (seen :: rest) last out final

/-- What each native call of the loop has to give, from a successful return of
that call at a reached state. A round starts only from `turnReady`. -/
structure ColdWildcardResolvingResumeLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (ready turnReady : State → Prop)
    (Round : Bool → State → Bool → ColdWildcardResolvingHistory → EgressAdvance State →
      ColdWildcardResolvingHistory → List Ab → Prop)
    (Pull : State → ColdWildcardResolvingHistory → Sockets → ColdWildcardResolvingHistory → List Ab → Prop) :
    Prop where
  drain : ∀ {start : State} {stack : Stack R MB} {dev : D} {before continues changed : Bool},
    LowerDrain driver now start.ifaceState.stack start.dev before stack dev continues changed →
    ready start →
    ready { start with ifaceState := { start.ifaceState with stack }, dev } ∧
      (continues = true → turnReady { start with ifaceState := { start.ifaceState with stack }, dev })
  /-- The reassemblies past their deadline end when the device refuses a frame of the drain. -/
  expire : ∀ {start : State} {ip : StackEffect.StackIp R MB},
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip →
    ready start → ready (start.withIp ip)
  round : ∀ idle {start : State} {before : Bool} {result : EgressAdvance State} {history : ColdWildcardResolvingHistory},
    egressRound isIp udpEmpty idle driver now tcp udp start before = ok result →
    ready start → turnReady start → history.At udp c₀ facts₀ n start.sockets →
    ∃ final reports, Round idle start before history result final reports ∧
      (match result with
        | .next mid _ => ready mid ∧ turnReady mid ∧ final.At udp c₀ facts₀ n mid.sockets
        | .stop out _ _ => ready out ∧ final.At udp c₀ facts₀ n out.sockets) ∧
      ∃ added lookupAdded, final.base.events = history.base.events.append added ∧ final.log = history.log ++ lookupAdded
  pull : ∀ {start : State} {set : Sockets} {history : ColdWildcardResolvingHistory},
    udpPulled udp start = ok set →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    ∃ final reports, Pull start history set final reports ∧ ready { start with sockets := set } ∧
      final.At udp c₀ facts₀ n set ∧
      ∃ added lookupAdded, final.base.events = history.base.events.append added ∧ final.log = history.log ++ lookupAdded
  textWaits : TextWaitsKept tcp ready
  finish : ∀ {start : State} {set : Sockets} {swept : Bool},
    sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) →
    ready start → ready { start with sockets := set }

section Calls

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready turnReady : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
variable {Round : Bool → EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → ColdWildcardResolvingHistory →
  EgressAdvance (EgressState R MB D TM UM TE UE B G C O U P Rows Addr) → ColdWildcardResolvingHistory → List Ab → Prop}
variable {Pull : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → ColdWildcardResolvingHistory →
  sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → ColdWildcardResolvingHistory → List Ab → Prop}

theorem ColdWildcardResolvingCalls.append {a b c : EgressLoopAt} {s mid out : State}
    {h h' h'' : ColdWildcardResolvingHistory} {first second : List Seen}
    (before : ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
      a s h first b mid h')
    (after : ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
      b mid h' second c out h'') :
    ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
      a s h (first ++ second) c out h'' := by
  induction before with
  | done => exact after
  | step call reached _ ih => exact .step call reached (ih after)

/-- Each entry is a native call, with what holds where it returned. -/
theorem ColdWildcardResolvingCalls.each {a b : EgressLoopAt} {s out : State} {h h' : ColdWildcardResolvingHistory}
    {calls : List Seen}
    (run : ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
      a s h calls b out h') :
    ∀ seen ∈ calls, ColdWildcardResolvingCall driver now tcp udp isIp udpEmpty tcpIdle Round Pull seen ∧
      seen.Reached udp c₀ facts₀ n ready turnReady := by
  induction run with
  | done => exact fun _ h => by cases h
  | step call reached _ ih => exact List.forall_mem_cons.mpr ⟨⟨call, reached⟩, ih⟩

/-- The logs at the end are the ones at the start with what each call added, in
call order. -/
theorem ColdWildcardResolvingCalls.logs {a b : EgressLoopAt} {s out : State} {h h' : ColdWildcardResolvingHistory}
    {calls : List Seen}
    (run : ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
      a s h calls b out h') :
    h'.base.events = h.base.events.append (coldWildcardResolvingAdded calls) ∧
      h'.log = h.log ++ calls.flatMap (·.lookupAdded) := by
  induction run with
  | done => exact ⟨(ColdWildcardEgressEvents.append_empty _).symm, (List.append_nil _).symm⟩
  | step _ reached _ ih =>
    refine ⟨?_, ?_⟩
    · rw [ih.1, reached.events, ColdWildcardEgressEvents.append_assoc]; rfl
    · rw [ih.2, reached.log, List.flatMap_cons, List.append_assoc]

theorem ColdWildcardResolvingCalls.reaches {a b : EgressLoopAt} {s out : State} {h h' : ColdWildcardResolvingHistory}
    {calls : List Seen} {set : Sockets}
    (run : ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
      a s h calls b out h') (at_ : h'.At udp c₀ facts₀ n set) : h.Reaches udp c₀ facts₀ n set :=
  ⟨h', _, _, at_, run.logs⟩

#print axioms ColdWildcardResolvingCalls.append
#print axioms ColdWildcardResolvingCalls.each
#print axioms ColdWildcardResolvingCalls.logs
#print axioms ColdWildcardResolvingCalls.reaches

end Calls

end StackGlue.Poll
