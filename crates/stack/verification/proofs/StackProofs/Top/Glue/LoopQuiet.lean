import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls

/-! # Where the egress loop first has nothing more to send

The loop gives the lookups that were put off their turn, or ends, only after rounds that stopped with nothing more to send
(`LoopQuiet`). Up to there no lookup takes the place of a known neighbor. `LoopQuiet.keeps`: what the loop carries holds
there, whatever the turn of the lookups does to it after. The rest of the loop is `LoopAfter`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- From `start` the loop comes to `mid`, the first state where its rounds stopped with nothing below the transports that goes
on, by phases that ended with another to follow. The rounds ended as `last` says: with nothing more to send, or
with the turns inside the host spent. -/
inductive LoopQuiet (p : PublicProfile) (isIp : Bool) (now : fictionet_core.Time) (last : EgressEnd) : Bool → Bool → p.State → p.State →
    Prop
  | here {udpEmpty tcpIdle before after marked asked : Bool} {start settled ready mid : p.State}
      (inside : PhaseSettles p.tcp p.udp start settled)
      (lower : LowerDrain isIp p.driver now p.tcp p.udp settled before .Nothing ready after)
      (turns : EgressRoundsAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp ready after mid marked last true)
      (stops : last = .quiet asked ∨ last = .spent)
      (quiet : StackEffect.goesOn p.udp mid.ifaceState.stack mid.sockets.udp.udp asked = ok false) :
      LoopQuiet p isIp now last udpEmpty tcpIdle start mid
  /-- A transport asked IP again before the layers below had sent all they had. -/
  | asked {udpEmpty tcpIdle before marked reported : Bool} {start settled next mid : p.State} {face : p.Iface} {set : p.Sockets}
      (inside : PhaseSettles p.tcp p.udp start settled)
      (lower : LowerDrain isIp p.driver now p.tcp p.udp settled before .Retry next marked)
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp next.ifaceState next.sockets = ok (reported, face, set))
      (rest : LoopQuiet p isIp now last false false ⟨face, next.dev, set⟩ mid) :
      LoopQuiet p isIp now last udpEmpty tcpIdle start mid
  | later {udpEmpty tcpIdle before after marked noFull reported : Bool} {start settled ready next mid : p.State}
      {ended : EgressEnd} {face : p.Iface} {set : p.Sockets} (inside : PhaseSettles p.tcp p.udp start settled)
      (lower : LowerDrain isIp p.driver now p.tcp p.udp settled before .Nothing ready after)
      (turns : EgressRoundsAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp ready after next marked ended noFull)
      (again : ended.settle p.tcp p.udp next marked = ok ((true, true), next))
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp next.ifaceState next.sockets = ok (reported, face, set))
      (rest : LoopQuiet p isIp now last false false ⟨face, next.dev, set⟩ mid) :
      LoopQuiet p isIp now last udpEmpty tcpIdle start mid

/-- What the loop carries there, by whether TCP is left out. A phase that is taken again leaves out no transport. -/
structure QuietCarries (p : PublicProfile) (isIp : Bool) (now : fictionet_core.Time) (Between Turn : Bool → p.State → Prop) :
    Prop where
  phase : ∀ udpEmpty tcpIdle, LoopKept p isIp udpEmpty tcpIdle now (Between tcpIdle) (Turn tcpIdle)
  whole : ∀ {tcpIdle : Bool} {s : p.State}, PublicLoopState p isIp s → Between tcpIdle s → Between false s
  again : ∀ {quiet : Bool} {s : p.State} {face : p.Iface} {set : p.Sockets},
    PublicLoopState p isIp s → Between false s →
    iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set) →
    Between false ⟨face, s.dev, set⟩

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : fictionet_core.Time} {Between Turn : Bool → p.State → Prop}

theorem LoopCarries.quiet (kept : LoopCarries p isIp now Between Turn) : QuietCarries p isIp now Between Turn where
  phase := kept.phase
  whole here held := kept.ended (ended := .again) (marked := false) here held rfl
  again := kept.again

/-- **What the loop carries holds where its rounds first stop.** Rounds that leave UDP out belong to a loop that
was started without UDP. -/
theorem LoopQuiet.keeps (laws : PublicPollStepLaws p) (kept : QuietCarries p isIp now Between Turn) {last : EgressEnd}
    {start mid : p.State} (run : LoopQuiet p isIp now last udpEmpty tcpIdle start mid) (here : PublicLoopState p isIp start)
    (carried : Between tcpIdle start) :
    PublicLoopState p isIp mid ∧ ∃ leftOut tcpIdle, (leftOut = true → udpEmpty = true) ∧ Between tcpIdle mid ∧
      StoppedRound p isIp leftOut tcpIdle now (Turn tcpIdle) mid last := by
  induction run with
  | @here udpEmpty tcpIdle _ _ _ asked _ _ _ _ inside lower turns stops quiet =>
    have once := kept.phase udpEmpty tcpIdle
    have carried := once.inside here carried inside
    have here := here.inside laws inside
    obtain ⟨there, between, round, spent⟩ :=
      rounds_kept laws once turns (here.drained laws lower) ((once.drain laws lower here carried).2.2 rfl)
    refine ⟨there, _, _, id, between, ?_⟩
    rcases stops with rfl | rfl
    · obtain ⟨_, _, public_, turn, round⟩ := round asked rfl
      exact ⟨_, _, _, _, public_, turn, round, quiet⟩
    · exact ⟨spent rfl, (StackEffect.goesOn_false quiet).1⟩
  | @asked udpEmpty tcpIdle _ _ _ _ _ _ _ _ _ inside lower pulled _ ih =>
    have once := kept.phase udpEmpty tcpIdle
    obtain ⟨⟨there, -⟩, between, -⟩ := once.drain laws lower (here.inside laws inside) (once.inside here carried inside)
    obtain ⟨there, _, _, named, stopped⟩ := ih (there.pull_phase laws pulled) (kept.again there (kept.whole there between) pulled)
    exact ⟨there, _, _, fun out => (nomatch named out), stopped⟩
  | @later udpEmpty tcpIdle _ _ _ _ _ _ _ _ _ _ _ _ _ inside lower turns _ pulled _ ih =>
    have once := kept.phase udpEmpty tcpIdle
    have carried := once.inside here carried inside
    have here := here.inside laws inside
    obtain ⟨there, between, -⟩ :=
      rounds_kept laws once turns (here.drained laws lower) ((once.drain laws lower here carried).2.2 rfl)
    obtain ⟨there, _, _, named, stopped⟩ := ih (there.pull_phase laws pulled) (kept.again there (kept.whole there between) pulled)
    exact ⟨there, _, _, fun out => (nomatch named out), stopped⟩

/-- The native round after it asked both transports. -/
local macro "asked" reads:ident : tactic => `(tactic| (
  unfold egressRoundReads at $reads:ident
  obtain ⟨_, clock, $reads⟩ := Library.bind_ok_inv $reads
  obtain ⟨_, due, $reads⟩ := Library.bind_ok_inv $reads
  obtain ⟨⟨_, _⟩, waiting, $reads⟩ := Library.bind_ok_inv $reads
  cases Library.ok_inj $reads
  unfold egressRound egressRoundBody
  simp only [clock, due, waiting, Std.bind_ok, uncurry_apply_pair]))

/-- The round is the one native round. -/
theorem EgressRoundAnswered.ran {s : p.State} {before noFull : Bool} {answer : EgressAdvance p.State}
    (round : EgressRoundAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before answer noFull) :
    egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before = ok answer := by
  cases round with
  | quiet reads idle => asked reads; simp only [idle]; rfl
  | nothing reads on turn | full reads on turn _ | sent reads on turn | retry reads on turn =>
    asked reads; simp only [on, ↓reduceIte, turn, Std.bind_ok, uncurry_apply_pair]

theorem EgressRoundsAnswered.ran {s out : p.State} {before marked noFull : Bool} {ended : EgressEnd}
    (run : EgressRoundsAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before out marked ended noFull) :
    UntilRun (egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp) s before out marked ended := by
  induction run with
  | stop done => exact .stop done.ran
  | next advanced _ ih => exact .next advanced.ran ih

theorem EgressPhaseAnswered.ran {s out : p.State} {before changed resume noFull : Bool}
    (phase : EgressPhaseAnswered p.driver now p.tcp p.udp isIp udpEmpty tcpIdle s before out changed resume noFull) :
    PhaseRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle s before out changed resume := by
  cases phase with
  | full inside lower _ settled => exact ⟨_, _, _, _, inside, .full lower, settled⟩
  | again inside lower settled => exact ⟨_, _, _, _, inside, .again lower, settled⟩
  | ready inside lower turns settled => exact ⟨_, _, _, _, inside, .ready lower turns.ran, settled⟩

theorem EgressResumeAnswered.ran {s out : p.State} {noFull : Bool}
    (run : EgressResumeAnswered p.driver now p.tcp p.udp isIp s out noFull) : ResumeRun p.driver now p.tcp p.udp isIp s out := by
  induction run with
  | stop pulled phase => exact .stop pulled phase.ran
  | again pulled phase _ ih => exact .again pulled phase.ran ih

/-- What the loop does from `mid` on: the turn of the lookups, and the phases it then takes again. -/
inductive LoopAfter (p : PublicProfile) (isIp : Bool) (now : fictionet_core.Time) (mid : p.State) : p.State → Prop
  | ends {marked changed asked : Bool} {out : p.State}
      (settled : (EgressEnd.quiet asked).settle p.tcp p.udp mid marked = ok ((changed, false), out)) :
      LoopAfter p isIp now mid out
  | again {marked changed asked : Bool} {next out : p.State}
      (settled : (EgressEnd.quiet asked).settle p.tcp p.udp mid marked = ok ((changed, true), next))
      (rest : EgressResumeAnswered p.driver now p.tcp p.udp isIp next out true) : LoopAfter p isIp now mid out

namespace LoopAfter

variable {mid out : p.State}

/-- It keeps what the loop carries. -/
theorem keeps (laws : PublicPollStepLaws p) (kept : LoopCarries p isIp now Between Turn) (run : LoopAfter p isIp now mid out)
    (here : PublicLoopState p isIp mid) (carried : Between tcpIdle mid) : PublicLoopState p isIp out ∧ Between false out := by
  cases run with
  | ends settled => exact ⟨here.settle laws settled, kept.ended here carried settled⟩
  | again settled rest => exact (rest.keeps laws kept (here.settle laws settled) (kept.ended here carried settled)).imp_right And.left

/-- It keeps what the calls of the sending side keep of Link. -/
theorem keeps_link {Kept : U64 → p.link.State → Prop} (kept : LinkSends Kept) (run : LoopAfter p isIp now mid out)
    (held : Kept mid.ifaceState.stack.last_now mid.ifaceState.stack.link) :
    Kept out.ifaceState.stack.last_now out.ifaceState.stack.link := by
  have settled {marked asked : Bool} {answer : Bool × Bool} {next : p.State}
      (run : (EgressEnd.quiet asked).settle p.tcp p.udp mid marked = ok (answer, next)) :
      Kept next.ifaceState.stack.last_now next.ifaceState.stack.link :=
    have ⟨_, taken, _, _, _, same, _⟩ := EgressEnd.settle_iface run
    same ▸ taken.keeps_link kept.want held
  cases run with
  | ends run => exact settled run
  | again run rest => exact resume_keeps_link kept rest.ran (settled run)

end LoopAfter

#print axioms LoopQuiet.keeps
#print axioms LoopAfter.keeps
#print axioms LoopAfter.keeps_link

end StackGlue.Poll
