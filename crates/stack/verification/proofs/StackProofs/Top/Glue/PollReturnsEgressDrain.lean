import StackProofs.Top.Glue.PollPublicPollJoinEgress
import IpLayer.Top.Routed.Clocks
import StackProofs.Top.Glue.PollBetween
import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollReturnsEgressTurn
import StackProofs.Top.Glue.PollReturnsUdpPull

/-! # The drain of Link and IP, with the transports' turns between, returns in the egress loop

A turn that sent leaves less to do (`egressLeft`), and a frame of Link or IP leaves the same and less for Link and IP
(`lowerDrainRank`). So the drain ends: the device has no room, a transport asks IP again, or nothing is left. Then the state is
ready for a turn of the transports. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p} {Holds : p.D → Prop} {tick : U64}

/-- UDP has a datagram waiting, and may want a poll now although it gives none. -/
def UdpWants (tick : U64) (s : p.State) : Prop :=
  sockets.udp.UdpSockets.waiting p.udp s.sockets.udp = ok true ∧
    ¬ UdpLayerTop.UdpSettled p.udp.fictionet_layer_udpmemoryMemoryInst tick s.sockets.udp.udp

/-- The stack asks UDP whether a datagram waits, unless a refusal waits for its pull. -/
theorem InEgress.asks_udp {s : p.State} (live : InEgress b Holds tick s) : ∃ waits,
    (if core.option.Option.is_none s.sockets.udp.udp.send_error then sockets.udp.UdpSockets.waiting p.udp s.sockets.udp
      else ok false) = ok waits ∧ (waits = true → sockets.udp.UdpSockets.waiting p.udp s.sockets.udp = ok true) := by
  obtain ⟨_, stands⟩ := live
  obtain ⟨waits, asked⟩ := udp_waiting_returns_tables p stands.reached.pollTables
  split
  · exact ⟨waits, asked, fun is => is ▸ asked⟩
  · exact ⟨false, rfl, nofun⟩

/-- No more is left to do, less after a unit sent or a retry, and less for the layers below or in all where nothing was
sent. UDP then wants a poll only if it did before. -/
private def BetweenLess (tick : U64) (went : iface.Went) (s next : p.State) : Prop :=
  egressLeft tick next ≤ egressLeft tick s ∧
    ((went = .Sent ∨ went = .Retry) → egressLeft tick next < egressLeft tick s) ∧
    (went = .Nothing → (lowerDrainRank next.ifaceState.stack ≤ lowerDrainRank s.ifaceState.stack ∧
      (UdpWants tick next → UdpWants tick s)) ∨ egressLeft tick next < egressLeft tick s)

private theorem BetweenLess.rfl {s : p.State} : BetweenLess tick .Nothing s s :=
  ⟨le_rfl, nofun, fun _ => .inl ⟨le_rfl, id⟩⟩

/-- **The clocks are set to the poll's.** Nothing has more to do, and the transports may have a turn. -/
theorem AtLower.clocks {s : p.State} (live : AtLower b Holds tick s) : ∃ start, BetweenClocked s start ∧
    AtTurn b Holds tick start ∧ egressLeft tick start ≤ egressLeft tick s ∧
    lowerDrainRank start.ifaceState.stack ≤ lowerDrainRank s.ifaceState.stack ∧ start.sockets.udp = s.sockets.udp := by
  obtain ⟨⟨m, stands⟩, settled⟩ := id live
  have small := stands.reached.lower.time_small
  obtain ⟨⟨_, _, _, atIp⟩, clock⟩ := stands.reached.lower.ip_reached
  obtain ⟨_, _, ticks, drops, burst⟩ := atIp.clocks_returns (by rwa [callNow_of_lt small] at clock) small
  have linked := LinkEffect.advance_eq (mem := p.link.mem) s.ifaceState.stack.link s.ifaceState.stack.last_now
  have clocked := BetweenClocked.mk (s := s) linked ticks drops
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, synced, -, ready⟩ :=
    public_between_law p clocked settled m stands.reached stands.synced
  exact ⟨_, clocked, ⟨next, ⟨follows.base.trans stands.base, there, synced, stands.holds, stands.clock⟩, ready⟩,
    egressLeft_le rfl burst le_rfl,
    Nat.add_le_add burst ((link_frames _).advance ⟨live.stands.called, le_rfl⟩ linked).2, rfl⟩

/-- **The transports' turn between two frames.** -/
private theorem AtLower.between (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost)
    (now : fictionet_core.Time) {s : p.State} (live : AtLower b Holds tick s) : ∃ went next,
      betweenFrames (isIpMediumBool b.medium) p.driver now p.tcp p.udp s = ok (went, next) ∧ AtLower b Holds tick next ∧
      BetweenLess tick went s next := by
  obtain ⟨waits, asked, waited⟩ := live.1.asks_udp
  obtain ⟨due, asks⟩ : ∃ due, transportsAsk p.tcp p.udp s = ok (due, waits) :=
    ⟨_, transports_ask.mpr ⟨rfl, asked⟩⟩
  by_cases idle : (due || waits) = true → iface.egress.LOCAL_TURN_LIMIT ≤ s.ifaceState.local_turns
  · exact ⟨_, _, between_ran.mpr (.still asks idle), live, .rfl⟩
  obtain ⟨some_, left⟩ := Classical.not_imp.mp idle
  obtain ⟨start, clocked, at_, le, rank, socks⟩ := live.clocks
  obtain ⟨gave, mid, sent, turned, after, work, marks⟩ := at_.turn steps sends now true due waits false rfl
  refine ⟨_, _, between_ran.mpr (.turn asks some_ left clocked turned), ?_⟩
  cases sent with
  | true =>
    have less := ((marks rfl).resolve_left nofun).trans_le le
    obtain ⟨m, stands, ready⟩ := after
    exact ⟨⟨⟨m, { stands with reached := stands.reached.gaveBetween }⟩, ready.settled⟩, less.le, fun _ => less,
      fun _ => .inr less⟩
  | false =>
    refine ⟨after.below, work.1.trans le, fun on => (work.2.1 on).trans_le le, fun none_ =>
      (work.2.2.1 none_).imp (fun ⟨kept, udp⟩ => ⟨kept ▸ rank, fun wants => ?_⟩) (·.trans_le le)⟩
    cases waits with
    | true =>
      obtain ⟨_, asked, -⟩ := udp
      have clock : start.ifaceState.stack.last_now = tick := by obtain ⟨_, stands, _⟩ := at_; exact stands.clock
      exact ⟨waited rfl, fun still => wants.2 (still.again (by rw [← socks, ← clock]; exact asked))⟩
    | false =>
      change UdpWants tick mid at wants
      unfold UdpWants at wants ⊢
      rwa [show mid.sockets.udp = s.sockets.udp from udp.trans socks] at wants

/-- What is left to do in a drain. -/
private noncomputable def drainLeft (tick : U64) (s : p.State) : EgressLeft ×ₗ ℕ :=
  toLex (egressLeft tick s, lowerDrainRank s.ifaceState.stack)

/-- What a drain that ended with nothing to send leaves: IP can send a message, or UDP wants a poll as it did not before, only
where less is left to do. -/
def QuietLess (tick : U64) (s out : p.State) : Prop :=
  (fictionet_layer_ip.Ip.ready (ipMem p.ip) out.ifaceState.stack.ip out.ifaceState.stack.last_now = ok true →
      egressLeft tick out < egressLeft tick s) ∧
    (UdpWants tick out → UdpWants tick s ∨ egressLeft tick out < egressLeft tick s)

/-- **One step of the drain.** One after which the drain goes on leaves less. -/
private theorem AtLower.drain_step (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost)
    (now : fictionet_core.Time) {s : p.State} (live : AtLower b Holds tick s) : ∃ went out,
      drainStep (isIpMediumBool b.medium) p.driver now p.tcp p.udp s = ok (went, out) ∧ AtLower b Holds tick out ∧
      egressLeft tick out ≤ egressLeft tick s ∧ (went = .Retry → egressLeft tick out < egressLeft tick s) ∧
      (GoesOn went out.ifaceState.stack → drainLeft tick out < drainLeft tick s ∧
        (UdpWants tick out → UdpWants tick s ∨ egressLeft tick out < egressLeft tick s)) ∧
      (went = .Nothing → (Eased out.ifaceState.stack → PublicDrained p now out) ∧ QuietLess tick s out) := by
  obtain ⟨went, mid, first, live, le, less, none_⟩ : ∃ went mid,
      transportsFirst (isIpMediumBool b.medium) p.driver now p.tcp p.udp s = ok (went, mid) ∧ AtLower b Holds tick mid ∧
        BetweenLess tick went s mid := by
    unfold transportsFirst
    split
    · exact live.between steps sends now
    · exact ⟨_, _, rfl, live, .rfl⟩
  unfold drainStep
  simp only [first, Std.bind_ok, uncurry_apply_pair]
  cases went with
  | Sent =>
    have less := less (.inl rfl)
    exact ⟨.Sent, mid, rfl, live, le, nofun, fun _ => ⟨Prod.Lex.toLex_lt_toLex.mpr (.inl less), fun _ => .inr less⟩, nofun⟩
  | Retry => exact ⟨.Retry, mid, rfl, live, le, fun _ => less (.inr rfl), (nomatch ·), nofun⟩
  | Full => exact ⟨.Full, mid, rfl, live, le, nofun, (nomatch ·), nofun⟩
  | Nothing =>
    obtain ⟨went, stack, dev, step, after⟩ := live.lower_step sends now
    have ran : lowerFrame p.driver now mid = ok (went, ⟨{ mid.ifaceState with stack }, dev, mid.sockets⟩) := by
      simp only [lowerFrame, step, Std.bind_ok, uncurry_apply_pair]
    have le' := egressLeft_le (tick := tick) (s := mid) (next := ⟨{ mid.ifaceState with stack }, dev, mid.sockets⟩) rfl
      (live.stands.ip_left step) le_rfl
    have wants (is : UdpWants tick mid) : UdpWants tick s ∨
        egressLeft tick (⟨{ mid.ifaceState with stack }, dev, mid.sockets⟩ : p.State) < egressLeft tick s :=
      (none_ rfl).imp (·.2 is) le'.trans_lt
    refine ⟨went, _, ran, after, le'.trans le, fun is => (lower_step_not_retry _ _ _ _ _ _ (is ▸ step)).elim,
      fun on => ⟨?_, wants⟩, ?_⟩
    · rcases none_ rfl with ⟨rank, -⟩ | less
      · exact Prod.Lex.toLex_strictMono (Prod.mk_lt_mk.mpr (.inr ⟨le'.trans le, (live.stands.rank_lt step on).trans_le rank⟩))
      · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (le'.trans_lt less))
    · rintro rfl
      obtain ⟨⟨m, stands⟩, settled⟩ := id live
      exact ⟨fun eased => ⟨mid, m, stands.reached, settled, ran, eased⟩,
        fun owes => (egressLeft_ip (s := mid) (next := ⟨{ mid.ifaceState with stack }, dev, mid.sockets⟩) rfl (live.stands.owes_lt step owes)).trans_le le, wants⟩

/-- What a drain that answered `went` leaves: no more to do, less after a retry, and with nothing to send all of it is drained. -/
def DrainLeaves (b : PublicBase p) (Holds : p.D → Prop) (tick : U64) (now : fictionet_core.Time) (s : p.State) (went : iface.Went)
    (out : p.State) : Prop :=
  AtLower b Holds tick out ∧
    egressLeft tick out ≤ egressLeft tick s ∧ (went = .Retry → egressLeft tick out < egressLeft tick s) ∧
    (went = .Nothing → PublicDrained p now out ∧ QuietLess tick s out)

/-- **The drain returns.** -/
theorem AtLower.drain (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time)
    (before : Bool) {s : p.State} (live : AtLower b Holds tick s) : ∃ went out changed,
      LowerDrain (isIpMediumBool b.medium) p.driver now p.tcp p.udp s before went out changed ∧ DrainLeaves b Holds tick now s went out := by
  induction left : drainLeft tick s using WellFoundedLT.induction generalizing s before with
  | _ n again =>
  subst left
  obtain ⟨went, mid, step, after, le, less, more, none_⟩ := live.drain_step steps sends now
  by_cases on : GoesOn went mid.ifaceState.stack
  · obtain ⟨fewer, wants⟩ := more on
    obtain ⟨went', out, changed, run, live', le', less', none'⟩ : ∃ went' out changed, LowerDrain _ p.driver now p.tcp p.udp s
        before went' out changed ∧ DrainLeaves b Holds tick now mid went' out := by
      rcases on with rfl | ⟨rfl, pressed⟩
      · obtain ⟨_, _, _, rest, facts⟩ := again _ fewer true after rfl
        exact ⟨_, _, _, .sent step rest, facts⟩
      · obtain ⟨_, _, _, rest, facts⟩ := again _ fewer before after rfl
        exact ⟨_, _, _, .dropped step pressed rest, facts⟩
    refine ⟨went', out, changed, run, live', le'.trans le, fun is => (less' is).trans_le le, fun is => ?_⟩
    obtain ⟨drained, owes, wants'⟩ := none' is
    exact ⟨drained, fun ready => (owes ready).trans_le le, fun is =>
      (wants' is).elim (fun is => (wants is).imp_right le'.trans_lt) fun less => .inr (less.trans_le le)⟩
  · by_cases quiet : went = .Nothing
    · subst quiet
      obtain ⟨⟨m, stands⟩, -⟩ := id after
      obtain ⟨⟨_, _, _, atIp⟩, -⟩ := stands.reached.lower.ip_reached
      have eased := Eased.of_not_pressed (IpEffect.ready_runs atIp.inv.owed) fun pressed => on (.inr ⟨rfl, pressed⟩)
      obtain ⟨drained, quiet⟩ := none_ rfl
      exact ⟨_, _, _, .idle step eased, after, le, nofun, fun _ => ⟨drained eased, quiet⟩⟩
    · exact ⟨_, _, _, .stop step (fun is => on (.inl is)) quiet, after, le, less, fun is => (quiet is).elim⟩

#print axioms AtLower.drain

end StackGlue.Poll
