import Library
import StackProofs.Effect.Tx.InsideIdle
import StackProofs.Effect.Tx.InsideRun
import StackProofs.Lemmas.StackMemory
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollEgressRun
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_until_blocked_loop

/-! # One phase of egress

What IP owes the host itself is settled first, and then lower output is drained. Only a drain that goes on can enter the
transport scheduler. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

/-- The state with IP's part replaced. -/
abbrev EgressState.withIp (s : EgressState lm im D TM UM TE UE B G C O U P Rows Addr)
    (ip : StackEffect.StackIp im) : EgressState lm im D TM UM TE UE B G C O U P Rows Addr :=
  { s with ifaceState := { s.ifaceState with stack := { s.ifaceState.stack with ip } } }

/-- What IP owes the host itself is settled, so that none of it is offered to the device. -/
inductive PhaseSettles (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) : EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Prop
  | mk {stack set} (call : StackEffect.Tx.settleDue (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp)
      start.ifaceState.stack start.sockets = ok (stack, set)) :
      PhaseSettles tcp udp start { start with ifaceState := { start.ifaceState with stack }, sockets := set }

/-- Nothing is owed and no reassembly is over: nothing changes. -/
theorem PhaseSettles.idle {start : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    (none_ : start.ifaceState.stack.ip.host.icmp.len = 0#usize)
    (later : start.ifaceState.stack.last_now < start.ifaceState.stack.ip.reasm.earliest) :
    PhaseSettles tcp udp start start :=
  .mk (by simp only [StackEffect.Tx.settleDue, StackEffect.Tx.inside_due_idle none_ later, Std.bind_ok, Bool.false_eq_true,
    ↓reduceIte])

/-- The initial lower drain either ends the phase or feeds the scheduler.
The lower phase does not touch the typed socket set. -/
inductive UntilBlockedRun
    (driver : device.Device D) (now : fictionet_core.Time)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) :
    EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Bool →
      EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Bool → EgressEnd → Prop
  /-- The device was full. -/
  | full {start : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
      {stack : stackOn! lm im} {dev : D} {before changed : Bool}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev false changed) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before
        { start with ifaceState := { start.ifaceState with stack }, dev } changed .full
  | ready {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
      {stack : stackOn! lm im} {dev : D} {before after changed : Bool} {ended : EgressEnd}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev true after)
      (turns : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
        { start with ifaceState := { start.ifaceState with stack }, dev } after out changed ended) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed ended

/-- A phase: what IP owes the host itself, its lower drain and its rounds, and then the call that ends it. -/
def PhaseRun
    (driver : device.Device D) (now : fictionet_core.Time)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool)
    (start : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) (before : Bool)
    (out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr) (changed resume : Bool) : Prop :=
  ∃ settled mid marked ended, PhaseSettles tcp udp start settled ∧
    UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle settled before mid marked ended ∧
    ended.settle tcp udp mid marked = ok ((changed, resume), out)

/-- What the rounds leave true, and the end of a phase keeps, holds after the phase. -/
@[elab_as_elim]
theorem PhaseRun.keeps
    {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {before changed resume : Bool}
    {Holds : EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Prop}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (ends : SettleKeeps tcp udp Holds)
    (rounds : ∀ {settled mid marked ended}, PhaseSettles tcp udp start settled →
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle settled before mid marked ended → Holds mid) : Holds out :=
  let ⟨_, _, _, _, settles, run, ends_⟩ := run
  EgressEnd.settle_keeps ends ends_ (rounds settles run)

/-- The phase under another driver whose rounds take the same steps. -/
theorem PhaseRun.under
    {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {before changed resume : Bool}
    {other : device.Device D}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (rounds : ∀ {settled mid : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {marked ended},
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle settled before mid marked ended →
        UntilBlockedRun other now tcp udp isIp udpEmpty tcpIdle settled before mid marked ended) :
    PhaseRun other now tcp udp isIp udpEmpty tcpIdle start before out changed resume :=
  let ⟨_, _, _, _, settles, run, ends⟩ := run
  ⟨_, _, _, _, settles, rounds run, ends⟩

theorem egress_phase_of_run
    {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle lm.mem im.mem driver tcp udp
      start.ifaceState now start.dev start.sockets before = ok ((changed, resume), out.toTuple) := by
  obtain ⟨_, mid, marked, ended, ⟨call⟩, run, settled⟩ := run
  obtain ⟨due, asked, call⟩ := Library.bind_ok_inv call
  unfold iface.egress.InterfaceOf.egress_until_blocked
  rw [asked, Std.bind_ok, call, Std.bind_ok, uncurry_apply_pair]
  cases run with
  | full lower =>
    obtain ⟨⟨_, _, _⟩, full, same⟩ := Library.bind_ok_inv settled
    cases Library.ok_inj same
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, full,
      EgressState.toTuple]
  | ready lower turns =>
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, ↓reduceIte,
      egress_until_blocked_of_run turns settled]

theorem egress_phase_to_run
    {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (returned : iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle lm.mem im.mem driver tcp udp
      start.ifaceState now start.dev start.sockets before = ok ((changed, resume), out.toTuple)) :
    PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume := by
  unfold iface.egress.InterfaceOf.egress_until_blocked at returned
  obtain ⟨due, asked, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨stack, set⟩, call, returned⟩ := Library.bind_ok_inv returned
  have settles : PhaseSettles tcp udp start _ := .mk (Library.bind_eq_ok.mpr ⟨due, asked, call⟩)
  obtain ⟨⟨continues, state, dev, marked⟩, read, rest⟩ := Library.bind_ok_inv returned
  have lower := lower_drain_to_run read
  have frame : { start.ifaceState with stack := state.stack } = state := by
    have same := Library.ok_inj ((lower_drain_of_run lower).symm.trans read)
    exact congrArg (fun result => result.2.1) same
  cases continues with
  | false =>
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at rest
    obtain ⟨⟨_, _, _⟩, full, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨_, _, _⟩ := out
    cases Library.ok_inj rest
    refine ⟨_, _, _, .full, settles, .full lower, ?_⟩
    simp only [EgressEnd.settle, frame, full, Std.bind_ok]
  | true =>
    obtain ⟨mid, marked, ended, run, settled⟩ := egress_until_blocked_to_run state dev set marked _ rest
    exact ⟨_, mid, marked, ended, settles, .ready lower (frame ▸ run), settled⟩

end StackGlue.Poll
