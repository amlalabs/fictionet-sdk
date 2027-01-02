import Library
import StackProofs.Lemmas.StackMemory
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollEgressRun
import StackProofs.Top.Glue.PollPhaseSettles
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_until_blocked_loop

/-! # One phase of egress

What IP owes the host itself is settled first, and then the layers below send, with the transports' turn between their
frames. Only where neither has more to send do the rounds of the transports follow. -/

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

/-- The drain ends the phase, or the rounds follow it. -/
inductive UntilBlockedRun
    (driver : device.Device D) (now : fictionet_core.Time)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) :
    EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Bool →
      EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Bool → EgressEnd → Prop
  /-- The device was full. -/
  | full {start out before changed} (lower : LowerDrain isIp driver now tcp udp start before .Full out changed) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed .full
  /-- A transport asks IP again. -/
  | again {start out before changed} (lower : LowerDrain isIp driver now tcp udp start before .Retry out changed) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed .again
  | ready {start mid out before after changed ended} (lower : LowerDrain isIp driver now tcp udp start before .Nothing mid after)
      (turns : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) mid after out changed ended) :
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed ended

/-- What the drain and each round keep, the phase's middle keeps. -/
theorem UntilBlockedRun.keeps
    {Rel : EgressState lm im D TM UM TE UE B G C O U P Rows Addr → EgressState lm im D TM UM TE UE B G C O U P Rows Addr → Prop}
    (trans : ∀ {a b c}, Rel a b → Rel b c → Rel a c)
    (drain : ∀ {a b went before changed}, LowerDrain isIp driver now tcp udp a before went b changed → Rel a b)
    (rounds : ∀ {a b before changed ended},
      UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a before b changed ended → Rel a b)
    {start out before changed ended}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed ended) : Rel start out := by
  cases run with
  | full lower | again lower => exact drain lower
  | ready lower turns => exact trans (drain lower) (rounds turns)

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
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, full, EgressState.toTuple]
  | again lower =>
    cases Library.ok_inj settled
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, EgressState.toTuple]
  | ready lower turns =>
    simp only [lower_drain_of_run lower, Std.bind_ok, uncurry_apply_pair, egress_until_blocked_of_run turns settled]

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
  obtain ⟨⟨went, face, dev, set, marked⟩, read, rest⟩ := Library.bind_ok_inv returned
  have lower := lower_drain_to_run (s := ⟨_, _, _⟩) read
  obtain ⟨_, _, _⟩ := out
  cases went with
  | Sent => exact absurd rfl lower.not_sent
  | Full =>
    obtain ⟨⟨_, _, _⟩, full, rest⟩ := Library.bind_ok_inv rest
    cases Library.ok_inj rest
    exact ⟨_, _, _, .full, settles, .full lower, by simp only [EgressEnd.settle, full, Std.bind_ok]⟩
  | Retry => cases Library.ok_inj rest; exact ⟨_, _, _, .again, settles, .again lower, rfl⟩
  | Nothing =>
    obtain ⟨mid, marked, ended, run, settled⟩ := egress_until_blocked_to_run face dev set marked _ rest
    exact ⟨_, mid, marked, ended, settles, .ready lower run, settled⟩

end StackGlue.Poll
