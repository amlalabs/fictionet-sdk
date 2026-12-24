import CoreProofs.Lemmas.Loop.Admissible
import Library
import StackProofs.Top.Glue.PollEgressRound
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_until_blocked_loop

/-! A finite run of scheduler rounds up to the first stop. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll


/-- Zero or more continuing rounds, followed by the actual terminal
round. The terminal writeback is part of the run. -/
inductive UntilRun {S : Type} (step : S → Bool → Result (EgressAdvance S)) :
    S → Bool → S → Bool → Bool → Prop
  | stop {s out : S} {before changed resume : Bool}
      (done : step s before = ok (.stop out changed resume)) :
      UntilRun step s before out changed resume
  | next {s mid out : S} {before after changed resume : Bool}
      (advanced : step s before = ok (.next mid after))
      (rest : UntilRun step mid after out changed resume) :
      UntilRun step s before out changed resume

/-- A total scheduler with a decreasing rank on each continuation
reaches its actual stop, with the invariant carried to that writeback.
The rank is supplied by the caller proving progress of the live layers. -/
theorem UntilRun.of_progress {S Rank : Type} {below : Rank → Rank → Prop}
    (wf : WellFounded below) {step : S → Bool → Result (EgressAdvance S)}
    (inv : S → Bool → Prop) (rank : S → Bool → Rank)
    (progress : ∀ s changed, inv s changed →
      ∃ result, step s changed = ok result ∧
        match result with
        | .next out after => inv out after ∧ below (rank out after) (rank s changed)
        | .stop out after _ => inv out after)
    (s : S) (changed : Bool) (start : inv s changed) :
    ∃ out after resume, UntilRun step s changed out after resume ∧ inv out after := by
  suffices ∀ r s changed, rank s changed = r → inv s changed →
      ∃ out after resume, UntilRun step s changed out after resume ∧ inv out after from
    this _ s changed rfl start
  intro rank0
  induction rank0 using wf.induction with
  | h rank0 ih =>
    intro state marked atRank live
    obtain ⟨result, ran, advances⟩ := progress state marked live
    cases result with
    | stop out after resume => exact ⟨out, after, resume, .stop ran, advances⟩
    | next mid after =>
      obtain ⟨nextLive, smaller⟩ := advances
      rw [atRank] at smaller
      obtain ⟨out, finalChanged, resume, rest, finalLive⟩ := ih _ smaller mid after rfl nextLive
      exact ⟨out, finalChanged, resume, .next ran rest, finalLive⟩

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

/-- The translated loop returns exactly the result of the finite round
run. In particular a TX denial ends with the last device writeback. -/
theorem egress_until_blocked_of_run
    {s out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
      s before out changed resume) :
    iface.egress.InterfaceOf.egress_until_blocked_loop isIp udpEmpty tcpIdle driver tcp udp
      s.ifaceState now s.dev s.sockets before = ok ((changed, resume), out.toTuple) := by
  induction run with
  | stop done =>
    rw [egress_until_blocked_unroll, ← egressRound_bind, done, Std.bind_ok]
  | next advanced _ ih =>
    rw [egress_until_blocked_unroll, ← egressRound_bind, advanced, Std.bind_ok]
    exact ih

/-- Any returned egress loop has a finite round run, including its final
stop reason. The induction observes only actual successful results. -/
theorem egress_until_blocked_to_run :
    ∀ (s : iface.InterfaceOf R MB) (dev : D)
      (socketSet : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) changed out,
      iface.egress.InterfaceOf.egress_until_blocked_loop isIp udpEmpty tcpIdle driver tcp udp
        s now dev socketSet changed = ok out →
      UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
        ⟨s, dev, socketSet⟩ changed ⟨out.2.1, out.2.2.1, out.2.2.2⟩ out.1.1 out.1.2 := by
  apply iface.egress.InterfaceOf.egress_until_blocked_loop.fixpoint_induct
    isIp udpEmpty tcpIdle driver tcp udp now
    (motive := fun loop => ∀ s dev socketSet changed out, loop s dev socketSet changed = ok out →
      UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
        ⟨s, dev, socketSet⟩ changed ⟨out.2.1, out.2.2.1, out.2.2.2⟩ out.1.1 out.1.2)
  · exact Loop.answers_admissible4 _
  · intro loop ih s dev socketSet changed out result
    have round : egressRoundBody isIp udpEmpty tcpIdle driver now tcp udp
        ⟨s, dev, socketSet⟩ changed
        (fun next after => loop next.ifaceState next.dev next.sockets after)
        (fun stop after resume => ok ((after, resume), stop.toTuple)) = ok out := by
      convert result using 1
      simp only [StackEffect.quiet_unasked]
      simp only [egressRoundBody, pullAfterRetry, udpPulled, EgressState.toTuple, choose_either, StackEffect.quiet_eq,
        Std.bind_ok, Std.bind_assoc]
      congr 1
    rw [← egressRound_bind] at round
    obtain ⟨advance, ran, rest⟩ := Library.bind_ok_inv round
    cases advance with
    | next mid after => exact .next ran (ih mid.ifaceState mid.dev mid.sockets after out rest)
    | stop finish after resume =>
      change ok ((after, resume), finish.toTuple) = ok out at rest
      have same := Library.ok_inj rest
      subst out
      cases finish
      exact .stop ran

#print axioms egress_until_blocked_to_run

#print axioms egress_until_blocked_of_run

end StackGlue.Poll
