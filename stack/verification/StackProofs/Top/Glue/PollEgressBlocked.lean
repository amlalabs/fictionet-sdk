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

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

/-- The state with IP's part replaced. -/
abbrev EgressState.withIp (s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr)
    (ip : StackEffect.StackIp R MB) : EgressState R MB D TM UM TE UE B G C O U P Rows Addr :=
  { s with ifaceState := { s.ifaceState with stack := { s.ifaceState.stack with ip } } }

/-- The initial lower drain either ends the phase or feeds the scheduler.
The lower phase does not touch the typed socket set. -/
inductive UntilBlockedRun
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) :
    EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool →
      EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → Bool → Prop
  /-- The device was full. IP is not asked when it refused the link's own frame, so the
  reassemblies past their deadline end here. -/
  | full {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {stack : Stack R MB} {ip : StackEffect.StackIp R MB} {dev : D} {before changed : Bool}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev false changed)
      (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) stack.ip stack.last_now = ok ip) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before
        { start with ifaceState := { start.ifaceState with stack := { stack with ip } }, dev } changed false
  | ready {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {stack : Stack R MB} {dev : D} {before after changed resume : Bool}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev true after)
      (turns : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
        { start with ifaceState := { start.ifaceState with stack }, dev } after out changed resume) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume

theorem egress_phase_of_run
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle driver tcp udp
      start.ifaceState now start.dev start.sockets before = ok ((changed, resume), out.toTuple) := by
  unfold iface.egress.InterfaceOf.egress_until_blocked
  cases run with
  | full lower ended =>
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true,
      ↓reduceIte, EgressState.toTuple]
    exact (congrArg (· >>= _) ended).trans (Std.bind_ok ..)
  | ready lower turns =>
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, ↓reduceIte,
      egress_until_blocked_of_run turns, EgressState.toTuple]

theorem egress_phase_to_run
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (returned : iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle driver tcp udp
      start.ifaceState now start.dev start.sockets before = ok ((changed, resume), out.toTuple)) :
    UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume := by
  unfold iface.egress.InterfaceOf.egress_until_blocked at returned
  obtain ⟨⟨continues, state, dev, marked⟩, read, rest⟩ := Library.bind_ok_inv returned
  have lower := lower_drain_to_run read
  have frame : { start.ifaceState with stack := state.stack } = state := by
    have same := Library.ok_inj ((lower_drain_of_run lower).symm.trans read)
    exact congrArg (fun result => result.2.1) same
  cases continues with
  | false =>
    obtain ⟨ip, ended, rest⟩ := Library.bind_ok_inv rest
    have same := Library.ok_inj rest
    have bits := congrArg Prod.fst same
    have tail := congrArg Prod.snd same
    have stateEq : { start with ifaceState := { start.ifaceState with stack := { state.stack with ip } }, dev } = out := by
      rw [show ({ start.ifaceState with stack := { state.stack with ip } } : iface.InterfaceOf R MB) =
        { state with stack := { state.stack with ip } } from
          congrArg (fun s : iface.InterfaceOf R MB => { s with stack := { state.stack with ip } }) frame]
      cases out
      simp only [EgressState.toTuple, Prod.mk.injEq] at tail
      obtain ⟨rfl, rfl, rfl⟩ := tail
      rfl
    have ⟨rfl, rfl⟩ := Prod.mk.inj bits
    rw [← stateEq]
    exact .full lower ended
  | true =>
    change iface.egress.InterfaceOf.egress_until_blocked_loop isIp udpEmpty tcpIdle driver tcp udp
      state now dev start.sockets marked = _ at rest
    refine .ready lower ?_
    have run := egress_until_blocked_to_run state dev start.sockets marked _ rest
    rw [frame]
    cases out
    exact run

end StackGlue.Poll
