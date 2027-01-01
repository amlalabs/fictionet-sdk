import CoreProofs.Lemmas.Loop.Admissible
import Library
import StackProofs.Top.Glue.PollEgressRound
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_until_blocked_loop

/-! A finite run of scheduler rounds up to the first stop. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll


/-- Zero or more continuing rounds, followed by the actual terminal
round. The terminal writeback is part of the run. -/
inductive UntilRun {S : Type} (step : S → Bool → Result (EgressAdvance S)) :
    S → Bool → S → Bool → EgressEnd → Prop
  | stop {s out : S} {before changed : Bool} {ended : EgressEnd}
      (done : step s before = ok (.stop out changed ended)) :
      UntilRun step s before out changed ended
  | next {s mid out : S} {before after changed : Bool} {ended : EgressEnd}
      (advanced : step s before = ok (.next mid after))
      (rest : UntilRun step mid after out changed ended) :
      UntilRun step s before out changed ended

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
    ∃ out after ended, UntilRun step s changed out after ended ∧ inv out after := by
  suffices ∀ r s changed, rank s changed = r → inv s changed →
      ∃ out after ended, UntilRun step s changed out after ended ∧ inv out after from
    this _ s changed rfl start
  intro rank0
  induction rank0 using wf.induction with
  | h rank0 ih =>
    intro state marked atRank live
    obtain ⟨result, ran, advances⟩ := progress state marked live
    cases result with
    | stop out after ended => exact ⟨out, after, ended, .stop ran, advances⟩
    | next mid after =>
      obtain ⟨nextLive, smaller⟩ := advances
      rw [atRank] at smaller
      obtain ⟨out, finalChanged, ended, rest, finalLive⟩ := ih _ smaller mid after rfl nextLive
      exact ⟨out, finalChanged, ended, .next ran rest, finalLive⟩

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

/-- The translated loop returns exactly the result of the finite round
run, its end settled. In particular a TX denial ends with the last device writeback. -/
theorem egress_until_blocked_of_run
    {s mid out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
    {before marked : Bool} {answer : Bool × Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s before mid marked ended)
    (settled : ended.settle tcp udp mid marked = ok (answer, out)) :
    iface.egress.InterfaceOf.egress_until_blocked_loop isIp udpEmpty tcpIdle lm.mem im.mem driver tcp udp
      s.ifaceState now s.dev s.sockets before = ok (answer, out.toTuple) := by
  induction run with
  | stop done =>
    rw [egress_until_blocked_unroll, ← egressRound_bind, done, Std.bind_ok]
    exact (congrArg (fun r => Std.bind r _) settled).trans (Std.bind_ok ..)
  | next advanced _ ih =>
    rw [egress_until_blocked_unroll, ← egressRound_bind, advanced, Std.bind_ok]
    exact ih settled

/-- Any returned egress loop has a finite round run, and the way it ended is settled. The induction observes
only actual successful results. -/
theorem egress_until_blocked_to_run :
    ∀ (s : ifaceOn! lm im) (dev : D)
      (socketSet : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) changed out,
      iface.egress.InterfaceOf.egress_until_blocked_loop isIp udpEmpty tcpIdle lm.mem im.mem driver tcp udp
        s now dev socketSet changed = ok out →
      ∃ mid marked ended, UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
          ⟨s, dev, socketSet⟩ changed mid marked ended ∧
        ended.settle tcp udp mid marked = ok (out.1, ⟨out.2.1, out.2.2.1, out.2.2.2⟩) := by
  apply iface.egress.InterfaceOf.egress_until_blocked_loop.fixpoint_induct
    isIp udpEmpty tcpIdle lm.mem im.mem driver tcp udp now
    (motive := fun loop => ∀ s dev socketSet changed out, loop s dev socketSet changed = ok out →
      ∃ mid marked ended, UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
          ⟨s, dev, socketSet⟩ changed mid marked ended ∧
        ended.settle tcp udp mid marked = ok (out.1, ⟨out.2.1, out.2.2.1, out.2.2.2⟩))
  · exact Loop.answers_admissible4 _
  · intro loop ih s dev socketSet changed out result
    have round : egressRoundBody isIp udpEmpty tcpIdle driver now tcp udp
        ⟨s, dev, socketSet⟩ changed
        (fun next after => loop next.ifaceState next.dev next.sockets after)
        (fun stop after ended => do
          let (answer, out) ← ended.settle tcp udp stop after
          ok (answer, out.toTuple)) = ok out := by
      convert result using 1
      simp only [egressRoundBody, pullAfterRetry, udpPulled, EgressState.toTuple, choose_either,
        EgressEnd.settle_ofTurn]
      simp only [EgressEnd.settle, uncurry_apply_pair, Std.bind_ok, Std.bind_assoc]
      congr 1
    rw [← egressRound_bind] at round
    obtain ⟨advance, ran, rest⟩ := Library.bind_ok_inv round
    cases advance with
    | next mid after =>
      obtain ⟨last, marked, ended, run, settled⟩ := ih mid.ifaceState mid.dev mid.sockets after out rest
      exact ⟨last, marked, ended, .next ran run, settled⟩
    | stop finish after ended =>
      obtain ⟨⟨_, _⟩, settled, rest⟩ := Library.bind_ok_inv rest
      obtain rfl := Library.ok_inj rest
      exact ⟨finish, after, ended, .stop ran, settled⟩

#print axioms egress_until_blocked_to_run

#print axioms egress_until_blocked_of_run

end StackGlue.Poll
