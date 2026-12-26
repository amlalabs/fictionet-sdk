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
      EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → EgressEnd → Prop
  /-- The device was full. IP is not asked when it refused the link's own frame, so the
  reassemblies past their deadline end here. -/
  | full {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {stack : Stack R MB} {ip : StackEffect.StackIp R MB} {dev : D} {before changed : Bool}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev false changed)
      (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) stack.ip stack.last_now = ok ip) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before
        { start with ifaceState := { start.ifaceState with stack := { stack with ip } }, dev } changed .full
  | ready {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {stack : Stack R MB} {dev : D} {before after changed : Bool} {ended : EgressEnd}
      (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev true after)
      (turns : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
        { start with ifaceState := { start.ifaceState with stack }, dev } after out changed ended) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed ended

/-- A phase: its lower drain and its rounds, and then what its end asks for. -/
def PhaseRun
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool)
    (start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr) (before : Bool)
    (out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr) (changed resume : Bool) : Prop :=
  ∃ mid ended, UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before mid changed ended ∧
    ended.settle tcp mid = ok out ∧ ended.resumes = resume

/-- What the rounds leave true, and TCP's two calls at a full device keep, holds after the phase. It may read
the bit the phase answers. -/
theorem PhaseRun.keeps_end
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {before changed resume : Bool}
    {Holds : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → Prop}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (rounds : ∀ {mid ended}, UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before mid changed ended →
      Holds mid ended.resumes)
    (waits : ∀ {mid : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {host},
      fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst mid.sockets.tcp.host
        mid.ifaceState.stack.last_now = ok host →
      ∀ {resume}, Holds mid resume → Holds { mid with sockets := { mid.sockets with tcp := { mid.sockets.tcp with host } } } resume)
    (timers : ∀ {mid : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {host},
      fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst mid.sockets.tcp.host
        mid.ifaceState.stack.last_now = ok host →
      ∀ {resume}, Holds mid resume → Holds { mid with sockets := { mid.sockets with tcp := { mid.sockets.tcp with host, touched := true } } } resume) :
    Holds out resume := by
  obtain ⟨mid, ended, run, settled, rfl⟩ := run
  obtain ⟨-, rfl⟩ | ⟨_, held, host, called, ran, rfl⟩ := EgressEnd.settle_cases settled
  · exact rounds run
  · exact timers (mid := { mid with sockets := { mid.sockets with tcp := { mid.sockets.tcp with host := held } } })
      ran (waits called (rounds run))

/-- `keeps_end` for what does not read the bit. -/
@[elab_as_elim] theorem PhaseRun.keeps
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {before changed resume : Bool}
    {Holds : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (rounds : ∀ {mid ended}, UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before mid changed ended → Holds mid)
    (waits : ∀ {mid : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {host},
      fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst mid.sockets.tcp.host
        mid.ifaceState.stack.last_now = ok host →
      Holds mid → Holds { mid with sockets := { mid.sockets with tcp := { mid.sockets.tcp with host } } })
    (timers : ∀ {mid : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {host},
      fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst mid.sockets.tcp.host
        mid.ifaceState.stack.last_now = ok host →
      Holds mid → Holds { mid with sockets := { mid.sockets with tcp := { mid.sockets.tcp with host, touched := true } } }) : Holds out :=
  run.keeps_end (Holds := fun out _ => Holds out) rounds (fun called _ => waits called) (fun ran _ => timers ran)

/-- TCP's call that lets held text wait keeps `ready`. -/
abbrev TextWaitsKept (tcp : sockets.TcpMemory TM TE B G C O)
    (ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop) : Prop :=
  ∀ {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {host},
    fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst start.sockets.tcp.host
      start.ifaceState.stack.last_now = ok host →
    ready start → ready { start with sockets := { start.sockets with tcp := { start.sockets.tcp with host } } }

/-- TCP's timer run at a full device (marking the table touched) keeps `ready`. -/
abbrev RunTimersKept (tcp : sockets.TcpMemory TM TE B G C O)
    (ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop) : Prop :=
  ∀ {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {host},
    fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst start.sockets.tcp.host
      start.ifaceState.stack.last_now = ok host →
    ready start → ready { start with sockets := { start.sockets with tcp := { start.sockets.tcp with host, touched := true } } }

/-- The phase under another driver whose rounds take the same steps. -/
theorem PhaseRun.under
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {before changed resume : Bool}
    {other : device.Device D}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (rounds : ∀ {mid ended}, UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before mid changed ended →
      UntilBlockedRun other now tcp udp isIp udpEmpty tcpIdle start before mid changed ended) :
    PhaseRun other now tcp udp isIp udpEmpty tcpIdle start before out changed resume :=
  let ⟨mid, ended, run, settled⟩ := run
  ⟨mid, ended, rounds run, settled⟩

theorem egress_phase_of_run
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle driver tcp udp
      start.ifaceState now start.dev start.sockets before = ok ((changed, resume), out.toTuple) := by
  obtain ⟨mid, ended, run, settled, rfl⟩ := run
  unfold iface.egress.InterfaceOf.egress_until_blocked
  cases run with
  | full lower ended =>
    obtain ⟨sockets, waits, same⟩ := Library.bind_ok_inv settled
    obtain rfl := Library.ok_inj same
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true,
      ↓reduceIte, StackEffect.full_eq, waits, EgressState.toTuple, EgressEnd.resumes]
    exact (congrArg (· >>= _) ended).trans (Std.bind_ok ..)
  | ready lower turns =>
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, ↓reduceIte,
      egress_until_blocked_of_run turns settled]

theorem egress_phase_to_run
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (returned : iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle driver tcp udp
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
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, StackEffect.full_eq, Std.bind_assoc,
      Std.bind_ok] at rest
    obtain ⟨ip, ended, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨sockets, waits, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨_, _, _⟩ := out
    have same := Library.ok_inj rest
    simp only [EgressState.toTuple, Prod.mk.injEq] at same
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := same
    refine ⟨_, .full, .full lower ended, ?_, rfl⟩
    simp only [EgressEnd.settle, waits, Std.bind_ok]
    exact congrArg (fun face => ok ((EgressState.mk face dev sockets).withIp ip)) frame
  | true =>
    obtain ⟨mid, ended, run, settled⟩ := egress_until_blocked_to_run state dev start.sockets marked _ rest
    exact ⟨mid, ended, .ready lower (frame ▸ run), settled⟩

end StackGlue.Poll
