import StackProofs.Acceptance.OnMemory
import Library
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.StackMemory
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollEgressRun
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_until_blocked_loop

/-! # One phase of egress

A phase starts by draining lower output. Only a drain that goes on can enter the transport scheduler. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

/-- The state with IP's part replaced. -/
abbrev EgressState.withIp (s : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr)
    (ip : StackEffect.StackIp R MB) : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr :=
  { s with ifaceState := { s.ifaceState with stack := { s.ifaceState.stack with ip } } }

/-- The initial lower drain either ends the phase or feeds the scheduler.
The lower phase does not touch the typed socket set. -/
inductive UntilBlockedRun
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) :
    EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr → Bool →
      EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr → Bool → EgressEnd → Prop
  /-- The device was full. IP is not asked when it refused the link's own frame, so the
  reassemblies past their deadline end here. -/
  | full {start : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr}
      {stack : stackOn! lm R MB} {ip : StackEffect.StackIp R MB} {dev : D} {before changed : Bool}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev false changed)
      (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) stack.ip stack.last_now = ok ip) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before
        { start with ifaceState := { start.ifaceState with stack := { stack with ip } }, dev } changed .full
  | ready {start out : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr}
      {stack : stackOn! lm R MB} {dev : D} {before after changed : Bool} {ended : EgressEnd}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev true after)
      (turns : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
        { start with ifaceState := { start.ifaceState with stack }, dev } after out changed ended) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed ended

/-- A phase: its lower drain and its rounds, and then the call that ends it. -/
def PhaseRun
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool)
    (start : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr) (before : Bool)
    (out : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr) (changed resume : Bool) : Prop :=
  ∃ mid marked ended, UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before mid marked ended ∧
    ended.settle tcp udp mid marked = ok ((changed, resume), out)

/-- What the rounds leave true, and the end of a phase keeps, holds after the phase. -/
@[elab_as_elim]
theorem PhaseRun.keeps
    {start out : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr} {before changed resume : Bool}
    {Holds : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (ends : SettleKeeps tcp udp Holds)
    (rounds : ∀ {mid marked ended},
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before mid marked ended → Holds mid) : Holds out :=
  let ⟨_, _, _, run, settled⟩ := run
  EgressEnd.settle_keeps ends settled (rounds run)

/-- The phase under another driver whose rounds take the same steps. -/
theorem PhaseRun.under
    {start out : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr} {before changed resume : Bool}
    {other : device.Device D}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (rounds : ∀ {mid marked ended},
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before mid marked ended →
        UntilBlockedRun other now tcp udp isIp udpEmpty tcpIdle start before mid marked ended) :
    PhaseRun other now tcp udp isIp udpEmpty tcpIdle start before out changed resume :=
  let ⟨_, _, _, run, settled⟩ := run
  ⟨_, _, _, rounds run, settled⟩

theorem egress_phase_of_run
    {start out : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle lm.mem driver tcp udp
      start.ifaceState now start.dev start.sockets before = ok ((changed, resume), out.toTuple) := by
  obtain ⟨mid, marked, ended, run, settled⟩ := run
  unfold iface.egress.InterfaceOf.egress_until_blocked
  cases run with
  | full lower ended =>
    obtain ⟨⟨_, _, _⟩, full, same⟩ := Library.bind_ok_inv settled
    cases Library.ok_inj same
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact (congrArg (· >>= _) ended).trans (by simp only [bind_tc_eq, Std.bind_ok, full, uncurry_apply_pair,
      EgressState.toTuple])
  | ready lower turns =>
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, ↓reduceIte,
      egress_until_blocked_of_run turns settled]

theorem egress_phase_to_run
    {start out : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (returned : iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle lm.mem driver tcp udp
      start.ifaceState now start.dev start.sockets before = ok ((changed, resume), out.toTuple)) :
    PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume := by
  unfold iface.egress.InterfaceOf.egress_until_blocked at returned
  obtain ⟨⟨continues, state, dev, marked⟩, read, rest⟩ := Library.bind_ok_inv returned
  have lower := lower_drain_to_run read
  have frame : { start.ifaceState with stack := state.stack } = state := by
    have same := Library.ok_inj ((lower_drain_of_run lower).symm.trans read)
    exact congrArg (fun result => result.2.1) same
  cases continues with
  | false =>
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at rest
    obtain ⟨ip, ended, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨⟨_, _, _⟩, full, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨_, _, _⟩ := out
    cases Library.ok_inj rest
    refine ⟨_, _, .full, .full lower ended, ?_⟩
    simp only [EgressEnd.settle]
    have face := congrArg (fun face : ifaceOn! lm R MB => { face with stack := { face.stack with ip } }) frame
    dsimp only at face
    rw [face, full, Std.bind_ok]
  | true =>
    obtain ⟨mid, marked, ended, run, settled⟩ := egress_until_blocked_to_run state dev start.sockets marked _ rest
    exact ⟨mid, marked, ended, .ready lower (frame ▸ run), settled⟩

end StackGlue.Poll
