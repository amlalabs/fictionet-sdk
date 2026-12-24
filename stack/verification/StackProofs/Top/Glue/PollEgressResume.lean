import CoreProofs.Lemmas.Loop.Admissible
import Library
import StackProofs.Top.Glue.PollEgressState
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_until_blocked_loop
import FictionetStack.Groups.iface_egress_InterfaceOf_resume_egress_loop

/-! Each completed egress resume is a finite sequence of blocking phases.
UDP's reports are taken before each phase. -/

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

/-- Each round has the UDP pre-pull, then the full egress result. The
resume bit of that result decides whether another round is needed. -/
inductive ResumeRun (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) :
    EgressState R MB D TM UM TE UE B G C O U P Rows Addr →
      EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop
  | stop {start finish : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {changed : Bool}
      (pulled : udpPulled udp start = ok ready)
      (phase : iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle driver tcp udp
        start.ifaceState now start.dev ready true = ok ((changed, false), finish.toTuple)) :
      ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start finish
  | again {start mid finish : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {changed : Bool}
      (pulled : udpPulled udp start = ok ready)
      (phase : iface.egress.InterfaceOf.egress_until_blocked isIp udpEmpty tcpIdle driver tcp udp
        start.ifaceState now start.dev ready true = ok ((changed, true), mid.toTuple))
      (rest : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle mid finish) :
      ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start finish

/-- A finite sequence of resume rounds gives the exact translated result. -/
theorem resume_egress_of_run
    {start finish : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start finish) :
    iface.egress.InterfaceOf.resume_egress_loop isIp udpEmpty tcpIdle driver tcp udp
      start.ifaceState now start.dev start.sockets = ok finish.toTuple := by
  induction run with
  | @stop start finish ready changed pulled phase =>
    obtain ⟨_, _, _, clock, pull, rfl⟩ := udpPulled_ran pulled
    rw [iface.egress.InterfaceOf.resume_egress_loop.eq_def]
    simp only [clock, pull, phase, Std.bind_ok, EgressState.toTuple,
      uncurry_apply_pair, Bool.false_eq_true, ite_false]
  | @again start mid finish ready changed pulled phase _ rest =>
    obtain ⟨_, _, _, clock, pull, rfl⟩ := udpPulled_ran pulled
    rw [iface.egress.InterfaceOf.resume_egress_loop.eq_def]
    simp only [clock, pull, phase, Std.bind_ok, EgressState.toTuple,
      uncurry_apply_pair, ↓reduceIte]
    exact rest

/-- A returned resume has a finite sequence of the actual rounds.
Fixpoint induction recovers the earlier states rather than replacing the
loop with a bound on its number of iterations. -/
theorem resume_egress_to_run :
    ∀ (s : iface.InterfaceOf R MB) (dev : D)
      (sockets : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) out,
      iface.egress.InterfaceOf.resume_egress_loop isIp udpEmpty tcpIdle driver tcp udp
        s now dev sockets = ok out →
      ResumeRun driver now tcp udp isIp udpEmpty tcpIdle ⟨s, dev, sockets⟩
        ⟨out.1, out.2.1, out.2.2⟩ := by
  apply iface.egress.InterfaceOf.resume_egress_loop.fixpoint_induct isIp udpEmpty tcpIdle
    driver tcp udp now (motive := fun loop => ∀ s dev sockets out, loop s dev sockets = ok out →
      ResumeRun driver now tcp udp isIp udpEmpty tcpIdle ⟨s, dev, sockets⟩ ⟨out.1, out.2.1, out.2.2⟩)
  · exact Loop.answers_admissible3 _
  · intro loop ih s dev sockets out returned
    dsimp only at returned
    obtain ⟨tick, clock, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨⟨_, us⟩, pull, afterPull⟩ := Library.bind_ok_inv returned
    have pulled : udpPulled udp ⟨s, dev, sockets⟩ = ok { sockets with udp := us } := by
      unfold udpPulled
      simp only [clock, pull, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨⟨⟨changed, again⟩, next, nextDev, nextSockets⟩, phase, rest⟩ :=
      Library.bind_ok_inv afterPull
    cases again with
    | false =>
      change ok (next, nextDev, nextSockets) = ok out at rest
      have same := Library.ok_inj rest
      subst out
      exact .stop pulled phase
    | true =>
      change loop next nextDev nextSockets = ok out at rest
      exact .again pulled phase (ih next nextDev nextSockets out rest)

#print axioms resume_egress_of_run
#print axioms resume_egress_to_run

end StackGlue.Poll
