import StackProofs.Top.Glue.LoopQuiet
import StackProofs.Top.Glue.PollNetTraceIpOne

/-! # The row that stands where the egress loop first has nothing more to send

The steps of a loop in which none answered Full start with a step of the layers below, and the turn of the lookups after the
first rounds that had nothing more to send has a row of its own (`EgressSteps.quiet_row`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)

/-- The steps of a phase and what follows start with a step of the layers below. -/
def LowerFirst (s : p.State) (steps : Steps) : Prop := ∃ after calls rest, steps = lowerStep p s after calls :: rest

theorem PhaseSteps.lower_first {s : p.State} {before : Bool} {steps : Steps}
    (made : PhaseSteps p isIp udpEmpty tcpIdle now s before steps) : LowerFirst s steps := by
  obtain ⟨_, _, _, _, _, _, _, -, first, -, -, rfl⟩ := made
  have lower {steps : Steps} (made : LowerSteps p now s steps) : LowerFirst s steps := by
    cases made with
    | last | sent => exact ⟨_, _, _, rfl⟩
  cases first with
  | full _ made | ready _ made => obtain ⟨_, _, _, rfl⟩ := lower made; exact ⟨_, _, _, rfl⟩

/-- The turn of the lookups that started at `mid` stands among the steps. -/
def LookupsRow (mid : p.State) (steps : Steps) : Prop :=
  ∃ first iface sockets calls rest, steps = first ++ ⟨.lookups ⟨mid.ifaceState, mid.sockets, iface, sockets⟩, calls⟩ :: rest

private theorem LookupsRow.around {mid : p.State} {steps : Steps} (row : LookupsRow mid steps) (a b : Steps) :
    LookupsRow mid (a ++ steps ++ b) := by
  obtain ⟨first, face, set, calls, rest, rfl⟩ := row
  exact ⟨a ++ first, face, set, calls, rest ++ b, by simp only [List.append_assoc, List.cons_append]⟩

/-- A phase had nothing more to send at its end, or another follows. -/
private theorem phase_row {s out : p.State} {before changed resume : Bool} {steps : Steps}
    (phase : EgressPhaseAnswered p.driver now p.tcp p.udp isIp udpEmpty tcpIdle s before out changed resume true)
    (made : PhaseSteps p isIp udpEmpty tcpIdle now s before steps) :
    (∃ mid, LoopQuiet p isIp now udpEmpty tcpIdle s mid ∧ LookupsRow mid steps ∧ ∃ marked asked,
        (EgressEnd.quiet asked).settle p.tcp p.udp mid marked = ok ((changed, resume), out)) ∨
      resume = true ∧ ∀ {reported face set mid},
        iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp out.ifaceState out.sockets = ok (reported, face, set) →
        LoopQuiet p isIp now false false ⟨face, out.dev, set⟩ mid → LoopQuiet p isIp now udpEmpty tcpIdle s mid := by
  obtain ⟨_, _, ended, _, _, _, _, run, -, -, -, rfl⟩ := made
  cases phase with
  | ready lower turns settled =>
    obtain ⟨rfl, rfl, rfl⟩ := until_blocked_one run (.ready lower turns.ran)
    cases ended with
    | full => exact (turns.not_full rfl rfl).elim
    | again =>
      cases Library.ok_inj settled
      exact .inr ⟨rfl, .later lower turns rfl⟩
    | quiet asked =>
      obtain ⟨same, rfl⟩ | off := EgressEnd.quiet_goes settled
      · cases same
        exact .inr ⟨rfl, .later lower turns settled⟩
      · exact .inl ⟨_, .here lower turns off, ⟨_, _, _, _, _, rfl⟩, _, _, settled⟩

private theorem resume_row {s out : p.State} {noFull : Bool} {steps : Steps}
    (run : EgressResumeAnswered p.driver now p.tcp p.udp isIp s out noFull) (none : noFull = true)
    (made : ResumeSteps p isIp now s steps) : ∃ reported face set mid,
      iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (reported, face, set) ∧
      LoopQuiet p isIp now false false ⟨face, s.dev, set⟩ mid ∧ LookupsRow mid steps ∧ LoopAfter p isIp now mid out := by
  induction run generalizing steps with
  | stop pulled phase =>
    subst none
    cases made with
    | stop pulled' _ _ made =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      obtain ⟨_, quiet, row, _, _, settled⟩ | ⟨on, -⟩ := phase_row phase made
      · exact ⟨_, _, _, _, pulled, quiet, by simpa using row.around _ [], .ends settled⟩
      · cases on
    | again pulled' _ phase' =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      cases (phase.ran.one phase').2.1
  | again pulled phase rest ih =>
    obtain ⟨rfl, rfl⟩ := noFull_and.mpr none
    cases made with
    | stop pulled' _ phase' =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      cases (phase.ran.one phase').2.1
    | again pulled' _ phase' made more =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      obtain ⟨rfl, -, -⟩ := phase.ran.one phase'
      obtain ⟨_, quiet, row, _, _, settled⟩ | ⟨-, goes⟩ := phase_row phase made
      · exact ⟨_, _, _, _, pulled, quiet, row.around _ _, .again settled rest⟩
      · obtain ⟨_, _, _, _, next, quiet, row, ends⟩ := ih rfl more
        exact ⟨_, _, _, _, pulled, goes next quiet, by simpa using row.around (_ ++ _) [], ends⟩

/-- **The row where the loop first has nothing more to send**, when no step of the loop answered Full. -/
theorem EgressSteps.quiet_row {start out : p.State} {before changed : Bool} {steps : Steps}
    (made : EgressSteps p isIp udpEmpty now start before steps)
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed true) :
    LowerFirst start steps ∧ ∃ tcpIdle mid, EgressQueueChoice p.tcp start udpEmpty tcpIdle ∧
      LoopQuiet p isIp now udpEmpty tcpIdle start mid ∧ LookupsRow mid steps ∧ LoopAfter p isIp now mid out := by
  obtain ⟨_, _, _, _, _, _, choice, phase', first, rest, rfl⟩ := made
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, _, rfl⟩ := first.lower_first
    exact ⟨_, _, _, rfl⟩
  generalize none : true = noFull at run
  cases run with
  | once choice' phase =>
    subst none
    obtain rfl := choice.one choice'
    obtain ⟨_, quiet, row, _, _, settled⟩ | ⟨on, -⟩ := phase_row phase first
    · exact ⟨_, _, choice, quiet, by simpa using row.around [] _, .ends settled⟩
    · cases on
  | resumed choice' phase tail =>
    obtain ⟨rfl, rfl⟩ := noFull_and.mpr none.symm
    obtain rfl := choice.one choice'
    obtain ⟨rfl, rfl, -⟩ := phase.ran.one phase'
    obtain ⟨_, quiet, row, _, _, settled⟩ | ⟨-, goes⟩ := phase_row phase first
    · exact ⟨_, _, choice, quiet, by simpa using row.around [] _, .again settled tail⟩
    · obtain ⟨_, _, _, _, pulled, quiet, row, ends⟩ := resume_row tail rfl (rest.1 rfl)
      exact ⟨_, _, choice, goes pulled quiet, by simpa using row.around _ [], ends⟩

#print axioms EgressSteps.quiet_row

end StackGlue.Poll
