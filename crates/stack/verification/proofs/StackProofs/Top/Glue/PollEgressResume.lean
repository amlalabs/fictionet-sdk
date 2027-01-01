import CoreProofs.Lemmas.Loop.Admissible
import FictionetStack.Groups.iface_egress_InterfaceOf_resume_egress_loop
import StackProofs.Top.Glue.PollEgressBlocked

/-! # The phases of egress that are taken again

Each completed resume is a finite sequence of rounds: the whole pull phase, which takes every report owed upwards,
and then a phase over all queues, since what was handed up may give TCP or UDP something to send. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool}

/-- The rounds of a resume. The last bit of a phase says whether another round follows. -/
inductive ResumeRun (driver : device.Device D) (now : fictionet_core.Time)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) (isIp : Bool) :
    State → State → Prop
  | stop {start finish : State} {face : ifaceOn! lm im} {set : Socks} {quiet changed : Bool}
      (pulled : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp start.ifaceState start.sockets = ok (quiet, face, set))
      (phase : PhaseRun driver now tcp udp isIp false false ⟨face, start.dev, set⟩ true finish changed false) :
      ResumeRun driver now tcp udp isIp start finish
  | again {start mid finish : State} {face : ifaceOn! lm im} {set : Socks} {quiet changed : Bool}
      (pulled : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp start.ifaceState start.sockets = ok (quiet, face, set))
      (phase : PhaseRun driver now tcp udp isIp false false ⟨face, start.dev, set⟩ true mid changed true)
      (rest : ResumeRun driver now tcp udp isIp mid finish) :
      ResumeRun driver now tcp udp isIp start finish

/-- What every pull phase and every phase of egress keeps, a resume keeps. -/
theorem ResumeRun.keeps {Rel : State → State → Prop} (trans : ∀ {a b c}, Rel a b → Rel b c → Rel a c)
    (pull : ∀ {s : State} {quiet face set},
      iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s.ifaceState s.sockets = ok (quiet, face, set) → Rel s ⟨face, s.dev, set⟩)
    (phase : ∀ {a b : State} {changed resume},
      PhaseRun driver now tcp udp isIp false false a true b changed resume → Rel a b)
    {start finish : State} (run : ResumeRun driver now tcp udp isIp start finish) : Rel start finish := by
  induction run with
  | stop pulled ran => exact trans (pull pulled) (phase ran)
  | again pulled ran _ rest => exact trans (trans (pull pulled) (phase ran)) rest

/-- The same rounds with another driver, over which every phase runs alike. -/
theorem ResumeRun.onDriver {other : device.Device D}
    (phase : ∀ {a b : State} {changed resume}, PhaseRun driver now tcp udp isIp false false a true b changed resume →
      PhaseRun other now tcp udp isIp false false a true b changed resume)
    {start finish : State} (run : ResumeRun driver now tcp udp isIp start finish) :
    ResumeRun other now tcp udp isIp start finish := by
  induction run with
  | stop pulled ran => exact .stop pulled (phase ran)
  | again pulled ran _ rest => exact .again pulled (phase ran) rest

/-- A finite sequence of resume rounds gives the exact translated result. -/
theorem resume_egress_of_run {start finish : State} (run : ResumeRun driver now tcp udp isIp start finish) :
    iface.egress.InterfaceOf.resume_egress_loop isIp lm.mem im.mem driver tcp udp
      start.ifaceState now start.dev start.sockets = ok finish.toTuple := by
  induction run with
  | stop pulled phase =>
    rw [iface.egress.InterfaceOf.resume_egress_loop.eq_def]
    simp [pulled, egress_phase_of_run phase, EgressState.toTuple]
  | again pulled phase _ rest =>
    rw [iface.egress.InterfaceOf.resume_egress_loop.eq_def]
    simpa [pulled, egress_phase_of_run phase, EgressState.toTuple] using rest

/-- A returned resume has a finite sequence of the actual rounds. Fixpoint induction recovers the earlier states
rather than replacing the loop with a bound on its number of iterations. -/
theorem resume_egress_to_run :
    ∀ (s : ifaceOn! lm im) (dev : D) (sockets : Socks) out,
      iface.egress.InterfaceOf.resume_egress_loop isIp lm.mem im.mem driver tcp udp s now dev sockets = ok out →
      ResumeRun driver now tcp udp isIp ⟨s, dev, sockets⟩ ⟨out.1, out.2.1, out.2.2⟩ := by
  apply iface.egress.InterfaceOf.resume_egress_loop.fixpoint_induct isIp lm.mem im.mem driver tcp udp now
    (motive := fun loop => ∀ s dev sockets out, loop s dev sockets = ok out →
      ResumeRun driver now tcp udp isIp ⟨s, dev, sockets⟩ ⟨out.1, out.2.1, out.2.2⟩)
  · exact Loop.answers_admissible3 _
  · intro loop ih s dev sockets out returned
    dsimp only at returned
    obtain ⟨⟨_, face, set⟩, pulled, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨⟨⟨changed, again⟩, next, nextDev, nextSockets⟩, phase, rest⟩ := Library.bind_ok_inv returned
    have ran := egress_phase_to_run (start := ⟨face, dev, set⟩) (out := ⟨next, nextDev, nextSockets⟩) phase
    cases again with
    | false => cases Library.ok_inj rest; exact .stop pulled ran
    | true => exact .again pulled ran (ih next nextDev nextSockets out rest)

/-- Each pull phase is followed by a phase of egress. Only a phase that asks for another round needs a smaller rank. -/
theorem ResumeRun.of_progress {Rank : Type} {below : Rank → Rank → Prop} (wf : WellFounded below)
    (inv : State → Prop) (rank : State → Rank)
    (progress : ∀ start, inv start → ∃ quiet face set out changed resume,
      iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp start.ifaceState start.sockets = ok (quiet, face, set) ∧
        PhaseRun driver now tcp udp isIp false false ⟨face, start.dev, set⟩ true out changed resume ∧
        inv out ∧ (resume = true → below (rank out) (rank start)))
    {start : State} (live : inv start) : ∃ out, ResumeRun driver now tcp udp isIp start out ∧ inv out := by
  induction left : rank start using wf.induction generalizing start with
  | h _ again =>
    subst left
    obtain ⟨_, _, _, out, _, resume, pulled, phase, kept, smaller⟩ := progress start live
    cases resume with
    | false => exact ⟨out, .stop pulled phase, kept⟩
    | true =>
      obtain ⟨final, rest, kept⟩ := again _ (smaller rfl) kept rfl
      exact ⟨final, .again pulled phase rest, kept⟩

#print axioms resume_egress_of_run
#print axioms resume_egress_to_run
#print axioms ResumeRun.of_progress

end StackGlue.Poll
