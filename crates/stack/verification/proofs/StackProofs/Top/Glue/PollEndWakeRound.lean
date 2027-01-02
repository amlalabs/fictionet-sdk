import StackProofs.Top.Glue.InsidePlace
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import StackProofs.Top.Glue.PollRefusedLoopRun
import StackProofs.Top.Glue.PollRefusedRun
import StackProofs.Top.Glue.PublicPollStates

/-! # The last round of the egress loop starts at a public state

`EgressLoopAnswered.last_round`: when no step of the loop answered Full, the loop ended with a round that
was followed by no other phase, and that round started ready for a turn, at a state that some model reaches. A
layer's proof says with `LoopKept` what it carries through the loop to that round. `EgressLoopAnswered.keeps`:
what outlasts a Full too holds where any loop ends. `EgressLoopAnswered.settles`: so does what every phase brings about
itself, by its first drain or by the end of the reassemblies at a full device. `EgressLoopAnswered.ends`: how any loop
ends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

variable (laws : PublicPollStepLaws p) {now : fictionet_core.Time} {isIp udpEmpty tcpIdle : Bool}

include laws

omit laws in
/-- What the loop carries from round to round: `Between` holds from the start of a phase to its last call, and `Turn`
where a round starts: after a frame of the layers below that had nothing to send, and after a turn that sent. -/
structure LoopKept (p : PublicProfile) (isIp udpEmpty tcpIdle : Bool) (now : fictionet_core.Time)
    (Between Turn : p.State → Prop) : Prop where
  lower : ∀ {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip} {went : iface.Went},
    PublicLowerState p isIp ⟨s, dev, set⟩ → Between ⟨s, dev, set⟩ →
    iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (went, stack, dev') →
    Between ⟨{ s with stack }, dev', set⟩
  last : ∀ {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip},
    PublicLowerState p isIp ⟨s, dev, set⟩ → Between ⟨s, dev, set⟩ →
    iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (.Nothing, stack, dev') →
    Turn ⟨{ s with stack }, dev', set⟩
  clocks : ∀ {s start : p.State}, PublicLowerState p isIp s → Between s → BetweenClocked s start → Between start
  inner : ∀ {s after : p.State} {due waits before marked : Bool} {went : iface.Went}, PublicTurnState p isIp s → Between s →
    s.AsksTcp due → iface.egress.InterfaceOf.turn isIp true p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets
      (due, waits) before = ok (went, after.ifaceState, after.dev, after.sockets, marked) → Between after
  gave : ∀ {s : p.State}, Between s → Between s.gaveBetween
  quiet : ∀ {s : p.State} {set : p.Sockets} {due waits : Bool}, Turn s →
    egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, waits, set) → Between { s with sockets := set }
  turn : ∀ {s after : p.State} {set : p.Sockets} {due waits before marked : Bool} {went : iface.Went},
    PublicTurnState p isIp { s with sockets := set } → Turn s →
    egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, waits, set) →
    iface.egress.InterfaceOf.turn isIp false p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev set (due, waits) before =
      ok (went, after.ifaceState, after.dev, after.sockets, marked) →
    Between after ∧ (went = .Sent → Turn after)
  inside : ∀ {s settled : p.State}, PublicLoopState p isIp s → Between s → PhaseSettles p.tcp p.udp s settled →
    Between settled

variable {Between Turn : p.State → Prop} (kept : LoopKept p isIp udpEmpty tcpIdle now Between Turn)

omit laws in
/-- What the whole loop carries, by whether TCP is left out: what a phase does last may ask for TCP again, and a phase
that is taken again starts with a pull and leaves out no transport. -/
structure LoopCarries (p : PublicProfile) (isIp : Bool) (now : fictionet_core.Time) (Between Turn : Bool → p.State → Prop) :
    Prop where
  phase : ∀ udpEmpty tcpIdle, LoopKept p isIp udpEmpty tcpIdle now (Between tcpIdle) (Turn tcpIdle)
  ended : ∀ {tcpIdle marked : Bool} {s out : p.State} {ended : EgressEnd} {answer : Bool × Bool},
    PublicLoopState p isIp s → Between tcpIdle s → ended.settle p.tcp p.udp s marked = ok (answer, out) → Between false out
  again : ∀ {quiet : Bool} {s : p.State} {face : p.Iface} {set : p.Sockets},
    PublicLoopState p isIp s → Between false s →
    iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set) →
    Between false ⟨face, s.dev, set⟩

omit laws in
/-- A loop that carries nothing. -/
theorem LoopCarries.nothing : LoopCarries p isIp now (fun _ _ => True) (fun _ _ => True) where
  phase _ _ := by constructor <;> intros <;> first | trivial | exact ⟨trivial, fun _ => trivial⟩
  ended _ _ _ := trivial
  again _ _ _ := trivial

omit laws in
/-- The rounds stopped at `mid` with nothing more to send, where IP has no message to send now and UDP, if it was asked for
a datagram, wants no poll now. With the public state the last round started from, and what the loop carried to it. -/
def QuietRound (p : PublicProfile) (isIp udpEmpty tcpIdle : Bool) (now : fictionet_core.Time) (Turn : p.State → Prop)
    (mid : p.State) : Prop :=
  ∃ s before marked asked, PublicTurnState p isIp s ∧ Turn s ∧
    EgressRoundAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before (.stop mid marked (.quiet asked)) true ∧
    StackEffect.goesOn p.udp mid.ifaceState.stack mid.sockets.udp.udp asked = ok false

omit laws in
/-- Such a round ended the loop. After it only the turn of the lookups changed. -/
def EndedByRound (p : PublicProfile) (isIp udpEmpty tcpIdle : Bool) (now : fictionet_core.Time) (Turn : p.State → Prop)
    (out : p.State) : Prop :=
  ∃ mid, QuietRound p isIp udpEmpty tcpIdle now Turn mid ∧
    out = mid.withStack { mid.ifaceState.stack with lookups := .Last }

omit laws in
/-- The rounds stopped at `mid` with a packet to the host itself that waits, as this poll has taken in as many as it may.
With the public state the last round started from, and what the loop carried to it. -/
def SpentRound (p : PublicProfile) (isIp udpEmpty tcpIdle : Bool) (now : fictionet_core.Time) (Turn : p.State → Prop)
    (mid : p.State) : Prop :=
  ∃ s before marked noFull, PublicTurnState p isIp s ∧ Turn s ∧
    EgressRoundAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before (.stop mid marked .spent) noFull

omit laws in
/-- That round had a turn that answered Full, and no turns inside the host are left. -/
theorem SpentRound.cases {Turn : p.State → Prop} {mid : p.State} (spent : SpentRound p isIp udpEmpty tcpIdle now Turn mid) :
    iface.egress.LOCAL_TURN_LIMIT ≤ mid.ifaceState.local_turns ∧ ∃ s set due waits before marked, PublicTurnState p isIp s ∧
      Turn s ∧ egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, waits, set) ∧
      iface.egress.InterfaceOf.turn isIp false p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev set (due, waits) before =
        ok (.Full, mid.ifaceState, mid.dev, mid.sockets, marked) := by
  obtain ⟨s, before, marked, noFull, public_, carried, round⟩ := spent
  generalize stops : EgressAdvance.stop mid marked .spent = answer at round
  cases round with
  | full reads _ turn =>
    obtain ⟨rfl, -, ends⟩ := EgressAdvance.stop.inj stops
    unfold EgressEnd.ofTurn at ends
    split at ends
    · exact ⟨‹_›, s, _, _, _, _, _, public_, carried, reads, turn⟩
    · cases ends
  | _ => cases stops

omit laws in
/-- The rounds stopped at `mid` with nothing below the transports that goes on now, by how they ended. -/
def StoppedRound (p : PublicProfile) (isIp udpEmpty tcpIdle : Bool) (now : fictionet_core.Time) (Turn : p.State → Prop)
    (mid : p.State) : EgressEnd → Prop
  | .quiet _ => QuietRound p isIp udpEmpty tcpIdle now Turn mid
  | .spent => SpentRound p isIp udpEmpty tcpIdle now Turn mid ∧ StackEffect.owesNow mid.ifaceState.stack = ok false
  | _ => False

omit laws in
/-- How a loop ends: by a round after which no phase follows, or, with the device full or the turns inside the host
spent, by what the phase does last. -/
def LoopEnd (p : PublicProfile) (isIp udpEmpty tcpIdle : Bool) (now : fictionet_core.Time) (Between Turn : p.State → Prop)
    (out : p.State) (noFull : Bool) : Prop :=
  EndedByRound p isIp udpEmpty tcpIdle now Turn out ∨
    ∃ (s : p.State) (marked changed : Bool) (ended : EgressEnd), PublicLoopState p isIp s ∧ Between s ∧
      ended.settle p.tcp p.udp s marked = ok ((changed, false), out) ∧
      (ended = .full ∧ noFull = false ∨ ended = .spent ∧ SpentRound p isIp udpEmpty tcpIdle now Turn s)

omit laws in
/-- A loop of which the device refused a frame may be a part of one of which it refused one. -/
theorem LoopEnd.within {Between Turn : p.State → Prop} {out : p.State} {noFull whole : Bool}
    (ends : LoopEnd p isIp udpEmpty tcpIdle now Between Turn out noFull) (refused : noFull = false → whole = false) :
    LoopEnd p isIp udpEmpty tcpIdle now Between Turn out whole :=
  ends.imp_right fun ⟨_, _, _, _, public_, between, settled, why⟩ =>
    ⟨_, _, _, _, public_, between, settled, why.imp_left (.imp_right refused)⟩

omit laws in
/-- With turns left and a device that refused nothing, a round ended the loop. -/
theorem LoopEnd.by_round {Between Turn : p.State → Prop} {out : p.State}
    (ends : LoopEnd p isIp udpEmpty tcpIdle now Between Turn out true)
    (left : out.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT) :
    EndedByRound p isIp udpEmpty tcpIdle now Turn out := by
  obtain round | ⟨_, _, _, _, -, -, settled, ⟨-, no⟩ | ⟨-, spent⟩⟩ := ends
  · exact round
  · cases no
  · rw [(EgressEnd.settle_beside settled).2] at left
    exact absurd left (Nat.not_lt.mpr spent.cases.1)

omit laws in
private theorem ofTurn_ne_quiet {s : p.Iface} {asked : Bool} : EgressEnd.ofTurn s ≠ .quiet asked := by
  unfold EgressEnd.ofTurn; split <;> nofun

omit laws in
/-- That round had no transport due, or a turn that answered Nothing. -/
theorem QuietRound.cases {Turn : p.State → Prop} {mid : p.State} (ended : QuietRound p isIp udpEmpty tcpIdle now Turn mid) :
    StackEffect.owesNow mid.ifaceState.stack = ok false ∧ ∃ s set due waits, PublicTurnState p isIp s ∧ Turn s ∧
      egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, waits, set) ∧
      (waits = true → udpLayerWake p.udp mid.sockets ≠ ok 0#u64) ∧
      ((due || waits) = false ∧ mid = { s with sockets := set } ∨ ∃ before marked,
        iface.egress.InterfaceOf.turn isIp false p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev set (due, waits) before =
          ok (.Nothing, mid.ifaceState, mid.dev, mid.sockets, marked)) := by
  obtain ⟨s, before, marked, asked, public_, carried, round, goes⟩ := ended
  obtain ⟨owes, wake⟩ := StackEffect.goesOn_false goes
  generalize stops : EgressAdvance.stop mid marked (.quiet asked) = answer at round
  cases round with
  | quiet reads idle =>
    obtain ⟨rfl, -, -⟩ := EgressAdvance.stop.inj stops
    exact ⟨owes, s, _, _, _, public_, carried, reads, fun asked => (idle (by simp [asked])).elim,
      .inl ⟨by simpa using idle, rfl⟩⟩
  | nothing reads _ turn =>
    obtain ⟨rfl, -, ends⟩ := EgressAdvance.stop.inj stops
    obtain rfl := EgressEnd.quiet.inj ends
    exact ⟨owes, s, _, _, _, public_, carried, reads, wake, .inr ⟨_, _, turn⟩⟩
  | full => exact absurd (EgressAdvance.stop.inj stops).2.2.symm ofTurn_ne_quiet
  | sent | retry => cases stops

include kept

/-- The transports' turn that a step of the drain starts with. -/
theorem LoopKept.transports {s out : p.State} {went : iface.Went}
    (gave : transportsFirst isIp p.driver now p.tcp p.udp s = ok (went, out)) (here : PublicLowerState p isIp s)
    (carried : Between s) : PublicLowerState p isIp out ∧ Between out := by
  unfold transportsFirst at gave
  split at gave
  · exact between_keeps (Turn := fun s => PublicTurnState p isIp s ∧ Between s) gave ⟨here, carried⟩
      (fun clocked => ⟨here.clocks laws clocked, kept.clocks here carried clocked⟩)
      (fun ⟨at_, held⟩ asks run => ⟨at_.turn laws run, kept.inner at_ held asks run⟩)
      (fun ⟨at_, held⟩ => ⟨at_.gave, kept.gave held⟩) (And.imp_left PublicTurnState.below)
  · cases Library.ok_inj gave; exact ⟨here, carried⟩

/-- One step of the drain. -/
theorem LoopKept.step {s out : p.State} {went : iface.Went}
    (step : drainStep isIp p.driver now p.tcp p.udp s = ok (went, out)) (here : PublicLowerState p isIp s)
    (carried : Between s) : PublicLowerState p isIp out ∧ Between out ∧ (went = .Nothing → Turn out) := by
  obtain ⟨⟨first, mid⟩, gave, step⟩ := Library.bind_ok_inv step
  have ⟨public_, between⟩ := kept.transports laws gave here carried
  cases first with
  | Nothing =>
    obtain ⟨⟨_, _, _⟩, ran, same⟩ := Library.bind_ok_inv step
    cases Library.ok_inj same
    exact ⟨public_.lower_step laws ran, kept.lower public_ between ran, fun nothing => kept.last public_ between (nothing ▸ ran)⟩
  | _ => cases Library.ok_inj step; exact ⟨public_, between, nofun⟩

/-- **The drain.** Where it stops with nothing to send, a round may start. -/
theorem LoopKept.drain {s out : p.State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp p.driver now p.tcp p.udp s before went out changed) (here : PublicLowerState p isIp s)
    (carried : Between s) : PublicLowerState p isIp out ∧ Between out ∧ (went = .Nothing → Turn out) := by
  induction run with
  | idle step | stop step => exact kept.step laws step here carried
  | dropped step _ _ ih | sent step _ ih =>
    have ⟨there, between, _⟩ := kept.step laws step here carried
    exact ih there between

theorem round_next {s next : p.State} {before after noFull : Bool} (here : PublicTurnState p isIp s) (carried : Turn s)
    (round : EgressRoundAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before (.next next after) noFull) :
    PublicTurnState p isIp next ∧ Turn next := by
  cases round with
  | sent reads _ turn =>
    exact ⟨(here.reads reads).turn laws (after := ⟨_, _, _⟩) turn,
      (kept.turn (after := ⟨_, _, _⟩) (here.reads reads) carried reads turn).2 rfl⟩

private theorem round_stop {s out : p.State} {before changed noFull : Bool} {ended : EgressEnd}
    (here : PublicTurnState p isIp s) (carried : Turn s)
    (round : EgressRoundAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before (.stop out changed ended) noFull) :
    PublicLoopState p isIp out ∧ Between out := by
  cases round with
  | quiet reads => exact ⟨(here.reads reads).between, kept.quiet carried reads⟩
  | nothing reads _ turn | full reads _ turn _ | retry reads _ turn =>
    exact ⟨((here.reads reads).turn laws (after := ⟨_, _, _⟩) turn).between,
      (kept.turn (after := ⟨_, _, _⟩) (here.reads reads) carried reads turn).1⟩

/-- **The rounds of a phase**: what holds where they stopped, and the last of them when they stopped with nothing more to
send or with the turns inside the host spent. -/
theorem rounds_kept {s out : p.State} {before changed noFull : Bool} {ended : EgressEnd}
    (run : EgressRoundsAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before out changed ended noFull)
    (here : PublicTurnState p isIp s) (carried : Turn s) :
    PublicLoopState p isIp out ∧ Between out ∧ (∀ asked, ended = .quiet asked → ∃ s before, PublicTurnState p isIp s ∧
      Turn s ∧ EgressRoundAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before
        (.stop out changed (.quiet asked)) true) ∧
      (ended = .spent → SpentRound p isIp udpEmpty tcpIdle now Turn out) := by
  induction run with
  | @stop _ out before changed _ ended done =>
    have ⟨there, between⟩ := round_stop laws kept here carried done
    refine ⟨there, between, fun asked once => ⟨_, before, here, carried, ?_⟩, fun once => ⟨_, before, changed, _, here, carried, once ▸ done⟩⟩
    subst once
    generalize stops : EgressAdvance.stop out changed (.quiet asked) = answer at done
    cases done with
    | quiet reads idle => exact .quiet reads idle
    | nothing reads enabled turn => exact .nothing reads enabled turn
    | full => exact absurd (EgressAdvance.stop.inj stops).2.2.symm ofTurn_ne_quiet
    | _ => cases stops
  | next advanced _ ih =>
    have ⟨there, carried⟩ := round_next laws kept here carried advanced
    exact ih there carried

omit kept in
/-- Where the device refused nothing, the rounds of a phase stopped with nothing more to send, with another phase to follow, or
with the turns inside the host spent. -/
theorem EgressRoundsAnswered.unrefused {s out : p.State} {before changed : Bool} {ended : EgressEnd}
    (run : EgressRoundsAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before out changed ended true)
    (here : PublicTurnState p isIp s) :
    ended = .again ∨ (∃ asked, ended = .quiet asked) ∨
      ended = .spent ∧ iface.egress.LOCAL_TURN_LIMIT ≤ out.ifaceState.local_turns := by
  obtain ⟨there, -, -, spent⟩ := rounds_kept laws (LoopCarries.nothing.phase udpEmpty tcpIdle) run here trivial
  cases ended with
  | again => exact .inl rfl
  | quiet asked => exact .inr (.inl ⟨asked, rfl⟩)
  | full => exact absurd (there.no_place (run.held rfl rfl).2) (run.held rfl rfl).1
  | spent => exact .inr (.inr ⟨rfl, (spent rfl).cases.1⟩)

/-- A phase, by what holds once what IP owes the host itself is settled. -/
private theorem phase_ends {start out : p.State} {before changed resume noFull : Bool}
    (phase : EgressPhaseAnswered p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before out changed resume noFull)
    (here : PublicLoopState p isIp start)
    (begins : ∀ {settled : p.State}, PhaseSettles p.tcp p.udp start settled → Between settled) :
    PublicLoopState p isIp out ∧
      (∃ (s : p.State) (marked : Bool) (ended : EgressEnd), PublicLoopState p isIp s ∧ Between s ∧
        ended.settle p.tcp p.udp s marked = ok ((changed, resume), out)) ∧
      (resume = false → LoopEnd p isIp udpEmpty tcpIdle now Between Turn out noFull) := by
  cases phase with
  | full inside lower place settled =>
    have ⟨⟨there, _⟩, between, _⟩ := kept.drain laws lower (here.inside laws inside) (begins inside)
    exact ⟨there.settle laws settled, ⟨_, _, _, there, between, settled⟩, fun _ =>
      .inr ⟨_, _, _, _, there, between, settled, .inl ⟨rfl, Bool.eq_false_iff.mpr fun none_ =>
        have ⟨left, held⟩ := place none_
        left (there.no_place held)⟩⟩⟩
  | again inside lower settled =>
    have ⟨⟨there, _⟩, between, _⟩ := kept.drain laws lower (here.inside laws inside) (begins inside)
    exact ⟨there.settle laws settled, ⟨_, _, _, there, between, settled⟩, fun once => by
      subst once; cases Library.ok_inj settled⟩
  | @ready _ _ _ _ _ _ _ _ _ _ last inside lower turns settled =>
    have here := here.inside laws inside
    obtain ⟨there, between, round, spent⟩ :=
      rounds_kept laws kept turns (here.drained laws lower) ((kept.drain laws lower here (begins inside)).2.2 rfl)
    refine ⟨there.settle laws settled, ⟨_, _, _, there, between, settled⟩, fun once => ?_⟩
    subst once
    cases last with
    | again => cases Library.ok_inj settled
    | quiet asked =>
      obtain ⟨s, _, public_, carried, round⟩ := round asked rfl
      obtain ⟨goes, -, last⟩ := EgressEnd.quiet_stops settled
      exact .inl ⟨_, ⟨s, _, _, _, public_, carried, round, goes⟩, last⟩
    | full =>
      exact .inr ⟨_, _, _, _, there, between, settled, .inl ⟨rfl, Bool.eq_false_iff.mpr fun none_ =>
        have ⟨left, place⟩ := turns.held rfl none_
        left (there.no_place place)⟩⟩
    | spent => exact .inr ⟨_, _, _, _, there, between, settled, .inr ⟨rfl, spent rfl⟩⟩

omit kept in
/-- A phase keeps what the loop carries. -/
theorem EgressPhaseAnswered.keeps {start out : p.State} {before changed resume noFull : Bool}
    (phase : EgressPhaseAnswered p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before out changed resume noFull)
    {Between Turn : Bool → p.State → Prop} (kept : LoopCarries p isIp now Between Turn)
    (here : PublicLoopState p isIp start) (carried : Between tcpIdle start) :
    PublicLoopState p isIp out ∧ Between false out ∧
      (resume = false → LoopEnd p isIp udpEmpty tcpIdle now (Between tcpIdle) (Turn tcpIdle) out noFull) := by
  have once := kept.phase udpEmpty tcpIdle
  have ⟨there, ⟨_, _, _, stopped, between, settled⟩, last⟩ := phase_ends laws once phase here (once.inside here carried)
  exact ⟨there, kept.ended stopped between settled, last⟩

omit kept in
/-- The phases that are taken again keep what the loop carries. -/
theorem EgressResumeAnswered.keeps {Between Turn : Bool → p.State → Prop} (kept : LoopCarries p isIp now Between Turn)
    {start out : p.State} {noFull : Bool} (run : EgressResumeAnswered p.driver now p.tcp p.udp isIp start out noFull)
    (here : PublicLoopState p isIp start) (carried : Between false start) :
    PublicLoopState p isIp out ∧ Between false out ∧
      LoopEnd p isIp false false now (Between false) (Turn false) out noFull := by
  induction run with
  | stop pulled phase =>
    obtain ⟨out, between, last⟩ :=
      phase.keeps laws kept (here.pull_phase laws pulled) (kept.again here carried pulled)
    exact ⟨out, between, last rfl⟩
  | again pulled phase _ ih =>
    obtain ⟨mid, carried, _⟩ :=
      phase.keeps laws kept (here.pull_phase laws pulled) (kept.again here carried pulled)
    obtain ⟨out, between, last⟩ := ih mid carried
    exact ⟨out, between, last.within fun full => by simp [full]⟩

omit kept in
private theorem loop_kept {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start) {Between Turn : Bool → p.State → Prop}
    (kept : LoopCarries p isIp now Between Turn)
    (carried : ∀ tcpIdle, EgressQueueChoice p.tcp start udpEmpty tcpIdle → Between tcpIdle start.begun) :
    PublicLoopState p isIp out ∧ Between false out ∧
      ∃ leftOut tcpIdle, (leftOut = true → udpEmpty = true) ∧
        LoopEnd p isIp leftOut tcpIdle now (Between tcpIdle) (Turn tcpIdle) out noFull := by
  cases run with
  | once choice phase =>
    obtain ⟨out, between, last⟩ := phase.keeps laws kept here.begun (carried _ choice)
    exact ⟨out, between, _, _, id, last rfl⟩
  | resumed choice phase tail =>
    obtain ⟨mid, carried, _⟩ := phase.keeps laws kept here.begun (carried _ choice)
    obtain ⟨out, between, last⟩ := tail.keeps laws kept mid carried
    exact ⟨out, between, false, false, nofun, last.within fun full => by simp [full]⟩

omit kept in
/-- **The last round of a loop with turns left, of which the device refused nothing**, with what the loop carried to it. A round
that leaves UDP out belongs to a loop that was started without UDP. -/
theorem EgressLoopAnswered.last_round {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (none : noFull = true) (left : out.ifaceState.local_turns < iface.egress.LOCAL_TURN_LIMIT)
    (here : PublicLoopState p isIp start) {Between Turn : Bool → p.State → Prop}
    (kept : LoopCarries p isIp now Between Turn)
    (carried : ∀ tcpIdle, EgressQueueChoice p.tcp start udpEmpty tcpIdle → Between tcpIdle start.begun) :
    PublicLoopState p isIp out ∧ ∃ leftOut tcpIdle, (leftOut = true → udpEmpty = true) ∧
      EndedByRound p isIp leftOut tcpIdle now (Turn tcpIdle) out :=
  let ⟨out, _, _, _, named, last⟩ := loop_kept laws run here kept carried
  ⟨out, _, _, named, (none ▸ last).by_round left⟩

omit kept in
/-- What outlasts every step holds where the loop ends, a Full or not. -/
theorem EgressLoopAnswered.keeps {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start) {Between Turn : Bool → p.State → Prop}
    (kept : LoopCarries p isIp now Between Turn)
    (carried : ∀ tcpIdle, EgressQueueChoice p.tcp start udpEmpty tcpIdle → Between tcpIdle start.begun) :
    PublicLoopState p isIp out ∧ Between false out :=
  (loop_kept laws run here kept carried).imp_right And.left

omit kept in
/-- **How any loop ends**: by its last round, or with a transport that has more to send. -/
theorem EgressLoopAnswered.ends {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start) {Between Turn : Bool → p.State → Prop}
    (kept : LoopCarries p isIp now Between Turn)
    (carried : ∀ tcpIdle, EgressQueueChoice p.tcp start udpEmpty tcpIdle → Between tcpIdle start.begun) :
    ∃ leftOut tcpIdle, LoopEnd p isIp leftOut tcpIdle now (Between tcpIdle) (Turn tcpIdle) out noFull :=
  let ⟨_, _, _, _, _, last⟩ := loop_kept laws run here kept carried
  ⟨_, _, last⟩

omit kept in
/-- What every phase brings about where it ends, whatever held before, holds where the loop ends. -/
theorem EgressLoopAnswered.of_phases {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start) {Ends : p.State → Prop}
    (phase : ∀ {start out : p.State} {udpEmpty tcpIdle before changed resume noFull : Bool},
      PublicLoopState p isIp start →
      EgressPhaseAnswered p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before out changed resume noFull →
      Ends out) :
    PublicLoopState p isIp out ∧ Ends out := by
  have phase {start out : p.State} {udpEmpty tcpIdle before changed resume noFull : Bool} (here : PublicLoopState p isIp start)
      (run : EgressPhaseAnswered p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before out changed resume noFull) :
      PublicLoopState p isIp out ∧ Ends out :=
    ⟨(run.keeps laws .nothing here trivial).1, phase here run⟩
  cases run with
  | once _ first => exact phase here.begun first
  | resumed _ first tail =>
    have mid := (phase here.begun first).1
    clear first here
    induction tail with
    | stop pulled last => exact phase (mid.pull_phase laws pulled) last
    | again pulled next _ ih => exact ih (phase (mid.pull_phase laws pulled) next).1

omit kept in
/-- What outlasts every step, the last of a phase too, and holds once what IP owes the host itself is settled whatever held
before, holds where the loop ends. -/
theorem EgressLoopAnswered.settles {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start) {Settled : p.State → Prop}
    (kept : ∀ udpEmpty tcpIdle, LoopKept p isIp udpEmpty tcpIdle now Settled Settled)
    (ended : ∀ {marked : Bool} {s out : p.State} {ended : EgressEnd} {answer : Bool × Bool},
      PublicLoopState p isIp s → Settled s → ended.settle p.tcp p.udp s marked = ok (answer, out) → Settled out)
    (begins : ∀ {s settled : p.State}, PublicLoopState p isIp s → PhaseSettles p.tcp p.udp s settled → Settled settled) :
    PublicLoopState p isIp out ∧ Settled out :=
  run.of_phases laws here fun here run =>
    have ⟨_, ⟨_, _, _, there, settled, last⟩, _⟩ := phase_ends laws (kept _ _) run here (begins here)
    ended there settled last

end StackGlue.Poll
