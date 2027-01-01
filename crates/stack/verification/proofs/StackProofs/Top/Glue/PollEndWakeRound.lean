import StackProofs.Top.Glue.InsidePlace
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollPublicPollJoinStackDrain
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollPublicPollJoinSettled
import StackProofs.Top.Glue.PollRefusedLoopRun
import StackProofs.Top.Glue.PollRefusedRun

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

/-- Some model reaches the state, and the state is ready for a turn of the transports. -/
def PublicTurnState (p : PublicProfile) (isIp : Bool) (state : p.State) : Prop :=
  ∃ m, PublicPollAt p state m ∧ PublicAtTurn p isIp state m

/-- The same between two phases, where the clock of Link may be behind. -/
def PublicLoopState (p : PublicProfile) (isIp : Bool) (state : p.State) : Prop :=
  ∃ m, PublicPollAt p state m ∧ PublicSynced p state m ∧ isIp = isIpMediumBool m.base.medium

/-- The egress loop starts to count its turns inside the host. -/
theorem PublicLoopState.begun {isIp : Bool} {state : p.State} : PublicLoopState p isIp state → PublicLoopState p isIp state.begun
  | ⟨m, at_, synced, medium⟩ => ⟨m, at_.withTurns _, synced, medium⟩

/-- And Link and IP may send: what IP owes the host itself is settled. -/
def PublicLowerState (p : PublicProfile) (isIp : Bool) (state : p.State) : Prop :=
  PublicLoopState p isIp state ∧ InsideSettled state.ifaceState.stack

theorem PublicTurnState.between {isIp : Bool} {state : p.State} :
    PublicTurnState p isIp state → PublicLoopState p isIp state
  | ⟨m, at_, turn⟩ => ⟨m, at_, turn.synced, turn.medium⟩

/-- There nothing that IP owes is for the host itself. -/
theorem PublicTurnState.settled {isIp : Bool} {state : p.State} :
    PublicTurnState p isIp state → InsideSettled state.ifaceState.stack
  | ⟨_, _, turn⟩ => turn.ready.settled

theorem PublicTurnState.below {isIp : Bool} {state : p.State} (here : PublicTurnState p isIp state) : PublicLowerState p isIp
    state :=
  ⟨here.between, here.settled⟩

/-- A step that keeps TCP's MTU leads from one such state to the next. -/
theorem PublicLoopState.step {isIp : Bool} {s out : p.State} {kept : PublicModel p → PublicModel p → Prop} {told : Prop}
    (here : PublicLoopState p isIp s) (step : PublicSyncedStep p kept s out told) : PublicLoopState p isIp out := by
  obtain ⟨m, at_, synced, medium⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, after, _⟩ := step m at_ synced
  exact ⟨next, there, after, by rw [follows.base]; exact medium⟩

/-- What the pull of UDP's reports keeps, the pull after a retry keeps. -/
private theorem pull_after_retry_keeps {At : p.State → Prop}
    (pull : ∀ {s : p.State} {set : p.Sockets}, At s → udpPulled p.udp s = ok set → At (s.withSockets set))
    {s : p.State} {set : p.Sockets} (held : At s) (run : pullAfterRetry p.udp s = ok set) : At (s.withSockets set) := by
  obtain ⟨_, rfl⟩ | ⟨_, run⟩ := pullAfterRetry_pulled run
  · exact held
  · exact pull held run

variable (laws : PublicPollStepLaws p) {now : fictionet_core.Time} {isIp udpEmpty tcpIdle : Bool}

include laws

/-- One step below the transports. -/
theorem PublicLowerState.lower_step {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip}
    {went : iface.Went} (here : PublicLowerState p isIp ⟨s, dev, set⟩)
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (went, stack, dev')) :
    PublicLowerState p isIp ⟨{ s with stack }, dev', set⟩ := by
  obtain ⟨⟨m, at_, synced, medium⟩, settled⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, _⟩ := laws.lowerStep (before := ⟨s, dev, set⟩) run settled m at_
  exact ⟨⟨next, there, by unfold PublicSynced at *; rw [follows.base]; exact synced, by rw [follows.base]; exact medium⟩,
    laws.lower_settled (before := ⟨s, dev, set⟩) run at_ settled⟩

theorem PublicLowerState.lower_drain {s : p.Iface} {stack stack' : stackOn! p.link p.ip} {dev dev' : p.D} {set : p.Sockets}
    {marked continues changed : Bool} (run : LowerDrain p.driver now stack dev marked stack' dev' continues changed)
    (here : PublicLowerState p isIp ⟨{ s with stack }, dev, set⟩) :
    PublicLowerState p isIp ⟨{ s with stack := stack' }, dev', set⟩ := by
  induction run with
  | idle step | retry step | blocked step => exact here.lower_step laws (s := { s with stack := _ }) step
  | sent step _ ih | dropped step _ _ ih => exact ih (here.lower_step laws (s := { s with stack := _ }) step)

/-- What IP owes the host itself is settled. -/
theorem PublicLoopState.inside {s settled : p.State} (here : PublicLoopState p isIp s)
    (settles : PhaseSettles p.tcp p.udp s settled) : PublicLowerState p isIp settled := by
  obtain ⟨m, at_, synced, medium⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, synced, -, done, -⟩ := laws.inside settles m at_ synced
  exact ⟨⟨next, there, synced, by rw [follows.base]; exact medium⟩, done⟩

/-- A drain that goes on leaves the state ready for a turn. -/
theorem PublicLowerState.drained {start : p.State} {stack : stackOn! p.link p.ip} {dev : p.D} {marked changed : Bool}
    (run : LowerDrain p.driver now start.ifaceState.stack start.dev marked stack dev true changed)
    (here : PublicLowerState p isIp start) :
    PublicTurnState p isIp ⟨{ start.ifaceState with stack }, dev, start.sockets⟩ := by
  obtain ⟨⟨_, before, _⟩, settled⟩ := id here
  obtain ⟨⟨m, at_, synced, medium⟩, -⟩ := here.lower_drain laws (s := start.ifaceState) (set := start.sockets) run
  exact ⟨m, at_, synced, laws.drain_ready run before settled at_, medium⟩

/-- The pull of UDP's reports. -/
theorem PublicLoopState.pull {start : p.State} {set : p.Sockets} (here : PublicLoopState p isIp start)
    (run : udpPulled p.udp start = ok set) : PublicLoopState p isIp (start.withSockets set) := by
  obtain ⟨_, _, _, clock, pulled, rfl⟩ := udpPulled_ran run
  obtain rfl := Library.ok_inj clock
  exact here.step (laws.udpPull pulled)

/-- The pull phase before a phase that is taken again. -/
theorem PublicLoopState.pull_phase {start : p.State} {quiet : Bool} {face : p.Iface} {set : p.Sockets}
    (here : PublicLoopState p isIp start)
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp start.ifaceState start.sockets = ok (quiet, face, set)) :
    PublicLoopState p isIp ⟨face, start.dev, set⟩ := here.step (laws.pullPhase run)

/-- Readiness for a turn is of the stack alone, so the pull keeps it. -/
theorem PublicTurnState.pull {start : p.State} {set : p.Sockets} (here : PublicTurnState p isIp start)
    (ready : ∀ m, PublicPollAt p (start.withSockets set) m → PublicTurnReady p (start.withSockets set) m)
    (run : pullAfterRetry p.udp start = ok set) : PublicTurnState p isIp (start.withSockets set) := by
  obtain ⟨m, at_, synced, medium⟩ := pull_after_retry_keeps (PublicLoopState.pull laws) here.between run
  exact ⟨m, at_, synced, ready m at_, medium⟩

omit laws in
/-- A round reads whether a transport is due, and gives TCP's table the clock. -/
theorem egress_round_reads_sockets {s : p.State} {set : p.Sockets} {due waits : Bool}
    (reads : egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, waits, set)) :
    set = { s.sockets with tcp := { s.sockets.tcp with now := s.ifaceState.stack.last_now } } := by
  unfold egressRoundReads at reads
  obtain ⟨_, clock, reads⟩ := Library.bind_ok_inv reads
  cases Library.ok_inj clock
  obtain ⟨_, -, reads⟩ := Library.bind_ok_inv reads
  obtain ⟨⟨_, _⟩, waiting, reads⟩ := Library.bind_ok_inv reads
  cases Library.ok_inj reads
  split at waiting
  · cases Library.ok_inj waiting; rfl
  · obtain ⟨_, -, waiting⟩ := Library.bind_ok_inv waiting
    cases Library.ok_inj waiting; rfl

omit laws in
/-- The table around TCP may change. -/
theorem PublicTurnState.table {s : p.State} (here : PublicTurnState p isIp s) {next : p.TcpTable}
    (host : next.host = s.sockets.tcp.host) : PublicTurnState p isIp (s.withTcp next) := by
  obtain ⟨m, at_, turn⟩ := here
  exact ⟨m, at_.tcpFacade host, turn.synced.withTcp (congrArg (·.device_mtu) host), { turn.ready with }, turn.medium⟩

omit laws in
/-- What a round reads leaves the state ready for its turn. -/
theorem PublicTurnState.reads {s : p.State} {set : p.Sockets} {due waits : Bool} (here : PublicTurnState p isIp s)
    (reads : egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, waits, set)) :
    PublicTurnState p isIp { s with sockets := set } := by
  rw [egress_round_reads_sockets reads]
  exact here.table (next := { s.sockets.tcp with now := s.ifaceState.stack.last_now }) rfl

/-- One step of TCP. -/
theorem PublicTurnState.tcp_step {s after : p.State} {went : iface.Went} (here : PublicTurnState p isIp s)
    (run : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : PublicTurnState p isIp after := by
  obtain ⟨m, at_, turn⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, ⟨synced, ready⟩, _⟩ :=
    laws.tcpStep (turn.medium.trans (by rw [at_.lower.medium])) run m at_ turn.synced turn.ready
  exact ⟨next, there, synced, ready, by rw [follows.base]; exact turn.medium⟩

/-- One step of UDP. -/
theorem PublicTurnState.udp_step {s after : p.State} {went : iface.Went} (here : PublicTurnState p isIp s)
    (run : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : PublicTurnState p isIp after := by
  obtain ⟨m, at_, turn⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, ⟨synced, ready⟩, _⟩ :=
    laws.udpStep (turn.medium.trans (by rw [at_.lower.medium])) run m at_ turn.synced turn.ready
  exact ⟨next, there, synced, ready, by rw [follows.base]; exact turn.medium⟩

/-- One turn of the transports. -/
theorem PublicTurnState.turn {start after : p.State} {due may changed marked : Bool} {went : iface.Went}
    (here : PublicTurnState p isIp start)
    (run : iface.egress.InterfaceOf.turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev start.sockets
      (due, may) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    PublicTurnState p isIp after := by
  obtain ⟨m, at_, turn⟩ := here
  obtain ⟨_, next, _, _, saw, there, _⟩ := public_turn_sent laws run at_ turn
  exact ⟨next, saw.there, there⟩

/-- A round that goes on is ready for the next one. -/
theorem PublicTurnState.next {s next : p.State} {before after noFull : Bool} (here : PublicTurnState p isIp s)
    (round : EgressRoundAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before (.next next after) noFull) :
    PublicTurnState p isIp next := by
  cases round with
  | sent reads _ turn =>
    exact (here.reads reads).turn laws (after := ⟨_, _, _⟩) turn
  | @retryDrained _ set' _ _ _ _ _ _ st dev nextDev lastDev stack last reads _ turn step drain pulled =>
    have turned : PublicTurnState p isIp ⟨st, dev, set'⟩ :=
      (here.reads reads).turn laws (after := ⟨_, _, _⟩) turn
    have stepped := turned.below.lower_step laws step
    have ready := stepped.drained laws (start := ⟨{ st with stack }, nextDev, set'⟩) drain
    refine ready.pull laws (fun m at_ => ?_) pulled
    obtain ⟨⟨_, before, _⟩, settled⟩ := stepped
    rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    all_goals exact laws.drain_ready (before := ⟨{ st with stack }, nextDev, set'⟩) drain before settled at_

/-- A round that stops leaves a public state. -/
theorem PublicTurnState.stop {s out : p.State} {before changed noFull : Bool} {ended : EgressEnd} (here : PublicTurnState p isIp s)
    (round : EgressRoundAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before (.stop out changed ended) noFull) :
    PublicLoopState p isIp out := by
  cases round with
  | quiet reads => exact (here.reads reads).between
  | nothing reads _ turn | full reads _ turn _ =>
    exact ((here.reads reads).turn laws (after := ⟨_, _, _⟩) turn).between
  | @retryIdle _ set' _ _ _ _ st dev _ _ _ reads _ turn step =>
    have turned : PublicTurnState p isIp ⟨st, dev, set'⟩ := (here.reads reads).turn laws (after := ⟨_, _, _⟩) turn
    exact (turned.below.lower_step laws step).1
  | @retryFull _ set' _ _ _ _ _ st dev _ _ reads _ turn step pulled =>
    have turned : PublicTurnState p isIp ⟨st, dev, set'⟩ := (here.reads reads).turn laws (after := ⟨_, _, _⟩) turn
    exact pull_after_retry_keeps (PublicLoopState.pull laws) (turned.below.lower_step laws step).1 pulled
  | @retryBlocked _ set' _ _ _ _ _ _ st dev nextDev _ stack _ reads _ turn step drain pulled =>
    have turned : PublicTurnState p isIp ⟨st, dev, set'⟩ := (here.reads reads).turn laws (after := ⟨_, _, _⟩) turn
    exact pull_after_retry_keeps (PublicLoopState.pull laws)
      ((turned.below.lower_step laws step).lower_drain laws (s := st) drain).1 pulled

/-- What a step below the transports keeps, a drain of them keeps. -/
theorem LowerDrain.keeps {Between : p.State → Prop}
    (lower : ∀ {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip} {went : iface.Went},
      PublicLowerState p isIp ⟨s, dev, set⟩ → Between ⟨s, dev, set⟩ →
      iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (went, stack, dev') →
      Between ⟨{ s with stack }, dev', set⟩)
    {s : p.Iface} {stack stack' : stackOn! p.link p.ip} {dev dev' : p.D} {set : p.Sockets}
    {marked continues changed : Bool} (run : LowerDrain p.driver now stack dev marked stack' dev' continues changed)
    (here : PublicLowerState p isIp ⟨{ s with stack }, dev, set⟩) (carried : Between ⟨{ s with stack }, dev, set⟩) :
    Between ⟨{ s with stack := stack' }, dev', set⟩ := by
  induction run with
  | @idle stack _ _ _ _ step | @retry stack _ _ _ _ step | @blocked stack _ _ _ _ step =>
    exact lower (s := { s with stack }) here carried step
  | @sent stack _ _ _ _ _ _ _ _ step _ ih | @dropped stack _ _ _ _ _ _ _ _ step _ _ ih =>
    exact ih (here.lower_step laws (s := { s with stack }) step) (lower (s := { s with stack }) here carried step)

omit laws in
/-- A packet to the host itself finds a place in a public state while turns are left. -/
theorem PublicLoopState.no_place {s : p.State} (here : PublicLoopState p isIp s)
    (none_ : NoPlaceInside s.ifaceState) : iface.egress.LOCAL_TURN_LIMIT ≤ s.ifaceState.local_turns := by
  obtain ⟨m, at_, -, -⟩ := here
  obtain ⟨_, _, _, _, _, _, ip⟩ := at_.ipRel.1
  rcases none_ with spent | ⟨rq, header, len, total, run, payload, sum, refused⟩
  · exact spent
  obtain ⟨fits, _, _, place, -⟩ := ip.place run payload sum
  rcases refused with no | no
  · cases Library.ok_inj (fits.symm.trans no)
  · cases Library.ok_inj (place.symm.trans no)

/-- What a phase does last leaves a public state. -/
theorem PublicLoopState.settle {s out : p.State} {ended : EgressEnd} {marked : Bool} {answer : Bool × Bool}
    (here : PublicLoopState p isIp s) (run : ended.settle p.tcp p.udp s marked = ok (answer, out)) :
    PublicLoopState p isIp out := here.step (laws.settle run)

omit laws in
/-- What the loop carries from round to round: `Between` holds from the start of a phase to its last call, and `Turn`
where a turn of the transports starts. -/
structure LoopKept (p : PublicProfile) (isIp udpEmpty tcpIdle : Bool) (now : fictionet_core.Time)
    (Between Turn : p.State → Prop) : Prop where
  lower : ∀ {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip} {went : iface.Went},
    PublicLowerState p isIp ⟨s, dev, set⟩ → Between ⟨s, dev, set⟩ →
    iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (went, stack, dev') →
    Between ⟨{ s with stack }, dev', set⟩
  drained : ∀ {s : p.State} {stack : stackOn! p.link p.ip} {dev : p.D} {marked changed : Bool},
    PublicLowerState p isIp s → Between s →
    LowerDrain p.driver now s.ifaceState.stack s.dev marked stack dev true changed →
    Turn ⟨{ s.ifaceState with stack }, dev, s.sockets⟩
  pull : ∀ {s : p.State} {set : p.Sockets}, Between s → udpPulled p.udp s = ok set → Between (s.withSockets set)
  pullTurn : ∀ {s : p.State} {set : p.Sockets}, Turn s → udpPulled p.udp s = ok set → Turn (s.withSockets set)
  quiet : ∀ {s : p.State} {set : p.Sockets} {due waits : Bool}, Turn s →
    egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, waits, set) → Between { s with sockets := set }
  turn : ∀ {s after : p.State} {set : p.Sockets} {due waits before marked : Bool} {went : iface.Went},
    PublicTurnState p isIp { s with sockets := set } → Turn s →
    egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, waits, set) →
    iface.egress.InterfaceOf.turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev set (due, waits) before =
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
theorem LoopCarries.nothing : LoopCarries p isIp now (fun _ _ => True) (fun _ _ => True) :=
  ⟨fun _ _ => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ => trivial, fun _ _ _ _ => ⟨trivial, fun _ => trivial⟩, fun _ _ _ => trivial⟩, fun _ _ _ => trivial,
    fun _ _ _ => trivial⟩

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
      iface.egress.InterfaceOf.turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev set (due, waits) before =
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
  · obtain ⟨_, _, same, -⟩ := EgressEnd.settle_iface settled
    rw [same] at left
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
        iface.egress.InterfaceOf.turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev set (due, waits) before =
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
  | sent | retryIdle | retryDrained => cases stops

include kept

theorem round_next {s next : p.State} {before after noFull : Bool} (here : PublicTurnState p isIp s) (carried : Turn s)
    (round : EgressRoundAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before (.next next after) noFull) :
    Turn next := by
  cases round with
  | sent reads _ turn =>
    exact (kept.turn (after := ⟨_, _, _⟩) (here.reads reads) carried reads turn).2 rfl
  | @retryDrained _ set' _ _ _ _ _ _ st dev nextDev _ stack _ reads _ turn step drain pulled =>
    have ready := here.reads reads
    have public_ : PublicLowerState p isIp ⟨st, dev, set'⟩ := (ready.turn laws (after := ⟨_, _, _⟩) turn).below
    have between := (kept.turn (after := ⟨st, dev, set'⟩) ready carried reads turn).1
    exact pull_after_retry_keeps kept.pullTurn (kept.drained (s := ⟨{ st with stack }, nextDev, set'⟩) (public_.lower_step laws step)
      (kept.lower public_ between step) drain) pulled

private theorem round_stop {s out : p.State} {before changed noFull : Bool} {ended : EgressEnd}
    (here : PublicTurnState p isIp s) (carried : Turn s)
    (round : EgressRoundAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before (.stop out changed ended) noFull) :
    Between out := by
  cases round with
  | quiet reads => exact kept.quiet carried reads
  | nothing reads _ turn =>
    exact (kept.turn (after := ⟨_, _, _⟩) (here.reads reads) carried reads turn).1
  | full reads _ turn _ =>
    exact (kept.turn (after := ⟨_, _, _⟩) (here.reads reads) carried reads turn).1
  | @retryIdle _ set' _ _ _ _ st dev _ _ _ reads _ turn step =>
    have ready := here.reads reads
    exact kept.lower (ready.turn laws (after := ⟨st, dev, set'⟩) turn).below
      (kept.turn (after := ⟨st, dev, set'⟩) ready carried reads turn).1 step
  | @retryFull _ set' _ _ _ _ _ st dev _ _ reads _ turn step pulled =>
    have ready := here.reads reads
    exact pull_after_retry_keeps kept.pull (kept.lower (ready.turn laws (after := ⟨st, dev, set'⟩) turn).below
      (kept.turn (after := ⟨st, dev, set'⟩) ready carried reads turn).1 step) pulled
  | @retryBlocked _ set' _ _ _ _ _ _ st dev nextDev _ stack _ reads _ turn step drain pulled =>
    have ready := here.reads reads
    have public_ : PublicLowerState p isIp ⟨st, dev, set'⟩ := (ready.turn laws (after := ⟨_, _, _⟩) turn).below
    have between := (kept.turn (after := ⟨st, dev, set'⟩) ready carried reads turn).1
    exact pull_after_retry_keeps kept.pull (LowerDrain.keeps laws kept.lower (s := st) drain (public_.lower_step laws step)
      (kept.lower public_ between step)) pulled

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
    refine ⟨here.stop laws done, round_stop laws kept here carried done, fun asked once =>
      ⟨_, before, here, carried, ?_⟩, fun once => ⟨_, before, changed, _, here, carried, once ▸ done⟩⟩
    subst once
    generalize stops : EgressAdvance.stop out changed (.quiet asked) = answer at done
    cases done with
    | quiet reads idle => exact .quiet reads idle
    | nothing reads enabled turn => exact .nothing reads enabled turn
    | full => exact absurd (EgressAdvance.stop.inj stops).2.2.symm ofTurn_ne_quiet
    | _ => cases stops
  | next advanced _ ih => exact ih (here.next laws advanced) (round_next laws kept here carried advanced)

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
  | full inside lower settled =>
    have here := here.inside laws inside
    have between := LowerDrain.keeps laws kept.lower lower here (begins inside)
    have there := (here.lower_drain laws lower).1
    exact ⟨there.settle laws settled, ⟨_, _, _, there, between, settled⟩, fun _ =>
        .inr ⟨_, _, _, _, there, between, settled, .inl ⟨rfl, rfl⟩⟩⟩
  | @ready _ _ _ _ _ _ _ _ _ _ _ last inside lower turns settled =>
    have here := here.inside laws inside
    obtain ⟨there, between, round, spent⟩ :=
      rounds_kept laws kept turns (here.drained laws lower) (kept.drained here (begins inside) lower)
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
    (ended : SettleKeeps p.tcp p.udp Settled)
    (begins : ∀ {s settled : p.State}, PublicLoopState p isIp s → PhaseSettles p.tcp p.udp s settled → Settled settled) :
    PublicLoopState p isIp out ∧ Settled out :=
  run.of_phases laws here fun here run =>
    have ⟨_, ⟨_, _, _, _, settled, last⟩, _⟩ := phase_ends laws (kept _ _) run here (begins here)
    EgressEnd.settle_keeps ended last settled

end StackGlue.Poll
