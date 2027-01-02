import StackProofs.Top.Glue.LoopQuiet
import StackProofs.Top.Glue.PollInterfaceApart
import StackProofs.Top.Glue.PollNetTraceIpOne

/-! # The row that stands where the rounds of the egress loop first stop

The steps of a loop start with what IP owes the host itself. When the device refused nothing, the turn of the lookups after
the first rounds that stopped has a row of its own (`EgressSteps.quiet_row`). When turns inside the host are left, those
rounds had nothing more to send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : fictionet_core.Time}

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)

/-- The steps of a phase and what follows start with what IP owes the host itself. -/
def SettleFirst (s : p.State) (steps : Steps) : Prop := ∃ settled rest, steps = settleStep p s settled :: rest

/-- The turn of the lookups that started at `mid` stands among the steps. -/
def LookupsRow (mid : p.State) (steps : Steps) : Prop :=
  ∃ first iface sockets calls rest, steps = first ++ ⟨.lookups ⟨mid.ifaceState, mid.sockets, iface, sockets⟩, calls⟩ :: rest

private theorem LookupsRow.around {mid : p.State} {steps : Steps} (row : LookupsRow mid steps) (a b : Steps) :
    LookupsRow mid (a ++ steps ++ b) := by
  obtain ⟨first, face, set, calls, rest, rfl⟩ := row
  exact ⟨a ++ first, face, set, calls, rest ++ b, by simp only [List.append_assoc, List.cons_append]⟩

/-- The loop first settles. -/
theorem EgressSteps.settles {start : p.State} {before : Bool} {steps : Steps}
    (made : EgressSteps p isIp udpEmpty now start before steps) : SettleFirst start.begun steps := by
  obtain ⟨_, _, _, _, _, _, -, -, ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, rfl⟩, _, rfl⟩ := made
  exact ⟨_, _, rfl⟩

variable (laws : PublicPollStepLaws p)

private theorem left_before {start out : p.State} (run : ResumeRun p.driver now p.tcp p.udp isIp start out)
    (left : out.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT) :
    start.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT :=
  Nat.lt_of_not_le fun spent => Nat.not_lt.mpr
    ((turns_grow _).resume (fun ran held => by obtain ⟨_, rfl⟩ := pull_phase_beside ran; exact held) run spent) left

include laws

/-- The rounds of a phase stopped, or another phase follows. -/
private theorem phase_row {s out : p.State} {before changed resume : Bool} {steps : Steps}
    (phase : EgressPhaseAnswered p.driver now p.tcp p.udp isIp udpEmpty tcpIdle s before out changed resume true)
    (here : PublicLoopState p isIp s) (made : PhaseSteps p isIp udpEmpty tcpIdle now s before steps) :
    (∃ mid last, LoopQuiet p isIp now last udpEmpty tcpIdle s mid ∧ LookupsRow mid steps ∧
        (out.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT → ∃ marked asked, last = .quiet asked ∧
          (EgressEnd.quiet asked).settle p.tcp p.udp mid marked = ok ((changed, resume), out))) ∨
      resume = true ∧ ∀ {reported face set mid last},
        iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp out.ifaceState out.sockets = ok (reported, face, set) →
        LoopQuiet p isIp now last false false ⟨face, out.dev, set⟩ mid → LoopQuiet p isIp now last udpEmpty tcpIdle s mid := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨call⟩, run, -, -, -, rfl⟩ := made
  cases phase with
  | full inside lower place =>
    have ⟨⟨there, _⟩, _⟩ := (LoopCarries.nothing.phase udpEmpty tcpIdle).drain laws lower (here.inside laws inside) trivial
    have ⟨left, held⟩ := place rfl
    exact (left (there.no_place held)).elim
  | again inside lower settled =>
    cases Library.ok_inj settled
    exact .inr ⟨rfl, .asked inside lower⟩
  | ready inside lower turns settled =>
    obtain ⟨call'⟩ := id inside
    cases Library.ok_inj (call.symm.trans call')
    obtain ⟨rfl, rfl, rfl⟩ := until_blocked_one run (.ready lower turns.ran)
    obtain rfl | ⟨asked, rfl⟩ | ⟨rfl, spent⟩ :=
      turns.unrefused laws ((here.inside laws inside).drained laws lower)
    · cases Library.ok_inj settled
      exact .inr ⟨rfl, .later inside lower turns rfl⟩
    · obtain ⟨same, rfl⟩ | off := EgressEnd.quiet_goes settled
      · cases same
        exact .inr ⟨rfl, .later inside lower turns settled⟩
      · exact .inl ⟨_, _, .here inside lower turns (.inl rfl) off, ⟨_ :: _, _, _, _, _, rfl⟩, fun _ => ⟨_, _, rfl, settled⟩⟩
    · have first (off : StackEffect.goesOn p.udp _ _ false = ok false) := LoopQuiet.here inside lower turns (.inr rfl) off
      have none_ (left : out.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT) : False :=
        Nat.not_lt.mpr spent ((EgressEnd.settle_beside settled).2 ▸ left)
      obtain ⟨same, goes⟩ | ⟨_, _, stopped, -⟩ := EgressEnd.spent_ran settled
      · obtain ⟨-, rfl⟩ | off := EgressEnd.quiet_goes goes
        · cases same
          exact .inr ⟨rfl, .later inside lower turns settled⟩
        · exact .inl ⟨_, _, first off, ⟨_ :: _, _, _, _, _, rfl⟩, fun left => (none_ left).elim⟩
      · exact .inl ⟨_, _, first (EgressEnd.quiet_stops stopped).1, ⟨_ :: _, _, _, _, _, rfl⟩, fun left => (none_ left).elim⟩

private theorem resume_row {s out : p.State} {noFull : Bool} {steps : Steps}
    (run : EgressResumeAnswered p.driver now p.tcp p.udp isIp s out noFull) (none : noFull = true)
    (here : PublicLoopState p isIp s) (made : ResumeSteps p isIp now s steps) : ∃ reported face set mid last,
      iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (reported, face, set) ∧
      LoopQuiet p isIp now last false false ⟨face, s.dev, set⟩ mid ∧ LookupsRow mid steps ∧
      (out.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT → LoopAfter p isIp now mid out ∧ ∃ asked, last = .quiet
          asked) := by
  induction run generalizing steps with
  | stop pulled phase =>
    subst none
    cases made with
    | stop pulled' _ _ made =>
      cases Library.ok_inj (pulled.symm.trans pulled')
      obtain ⟨_, _, quiet, row, ends⟩ | ⟨on, -⟩ := phase_row laws phase (here.pull_phase laws pulled) made
      · exact ⟨_, _, _, _, _, pulled, quiet, by simpa using row.around _ [], fun left =>
          have ⟨_, _, is, settled⟩ := ends left
          ⟨.ends settled, _, is⟩⟩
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
      have here := here.pull_phase laws pulled
      obtain ⟨_, _, quiet, row, ends⟩ | ⟨-, goes⟩ := phase_row laws phase here made
      · exact ⟨_, _, _, _, _, pulled, quiet, row.around _ _, fun left =>
          have ⟨_, _, is, settled⟩ := ends (left_before rest.ran left)
          ⟨.again settled rest, _, is⟩⟩
      · obtain ⟨_, _, _, _, _, next, quiet, row, ends⟩ := ih rfl (phase.keeps laws .nothing here trivial).1 more
        exact ⟨_, _, _, _, _, pulled, goes next quiet, by simpa using row.around (_ ++ _) [], ends⟩

/-- **The row where the rounds of the loop first stop**, when the device refused nothing. With turns inside the host left they had
nothing more to send. -/
theorem EgressSteps.quiet_row {start out : p.State} {before changed : Bool} {steps : Steps}
    (made : EgressSteps p isIp udpEmpty now start before steps)
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed true)
    (here : PublicLoopState p isIp start.begun) :
    SettleFirst start.begun steps ∧ ∃ tcpIdle mid last, EgressQueueChoice p.tcp start udpEmpty tcpIdle ∧
      LoopQuiet p isIp now last udpEmpty tcpIdle start.begun mid ∧ LookupsRow mid steps ∧
      (out.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT → LoopAfter p isIp now mid out ∧ ∃ asked, last = .quiet
          asked) := by
  refine ⟨made.settles, ?_⟩
  obtain ⟨_, _, _, _, _, _, choice, phase', first, rest, rfl⟩ := made
  obtain ⟨_, none, run⟩ : ∃ noFull, true = noFull ∧
      EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull := ⟨_, rfl, run⟩
  cases run with
  | once choice' phase =>
    subst none
    obtain rfl := choice.one choice'
    obtain ⟨_, _, quiet, row, ends⟩ | ⟨on, -⟩ := phase_row laws phase here first
    · exact ⟨_, _, _, choice, quiet, by simpa using row.around [] _, fun left =>
        have ⟨_, _, is, settled⟩ := ends left
        ⟨.ends settled, _, is⟩⟩
    · cases on
  | resumed choice' phase tail =>
    obtain ⟨rfl, rfl⟩ := noFull_and.mpr none.symm
    obtain rfl := choice.one choice'
    obtain ⟨rfl, rfl, -⟩ := phase.ran.one phase'
    obtain ⟨_, _, quiet, row, ends⟩ | ⟨-, goes⟩ := phase_row laws phase here first
    · exact ⟨_, _, _, choice, quiet, by simpa using row.around [] _, fun left =>
        have ⟨_, _, is, settled⟩ := ends (left_before tail.ran left)
        ⟨.again settled tail, _, is⟩⟩
    · obtain ⟨_, _, _, _, _, pulled, quiet, row, ends⟩ := resume_row laws tail rfl (phase.keeps laws .nothing here trivial).1
          (rest.1 rfl)
      exact ⟨_, _, _, choice, goes pulled quiet, by simpa using row.around _ [], ends⟩

#print axioms EgressSteps.quiet_row

end StackGlue.Poll
