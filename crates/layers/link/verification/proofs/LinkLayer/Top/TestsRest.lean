import LinkLayer.Effect.Discovery.Emit
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersQuiet
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Top.Called
import LinkLayer.Top.LookupOwed
import LinkLayer.Top.PulledUp
import LinkLayer.Top.TellsNone
import LinkLayer.Top.WantRetry

/-! # After a `pull`, no test of an address ends at the same time

`TestsRest now owed s`: at `now` no test of an address of the host is over in the link `s`, and Link has a report that an
address is assigned queued for IP only if `owed`. A `pull` at `now` leaves the first (`TestsRest.of_pull`), and every call
to send at `now` keeps both (`testsRestKeeper`): a test that starts then takes a retransmission interval. So once a `pull`
at `now` handed nothing up, no such report is queued before the clock moves on or a frame comes. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {now : U64} {owed : Prop}

/-- At the time `t` no test of an address of the host is over. -/
def Tested (link : lm.State) (t : Nat) : Prop :=
  ∀ i < link.nd.own_len.val, ∀ own, link.nd.own.val[i]? = some own → own.state = .Tentative → own.dad.sent.val = 1 →
    t < own.last.val + link.nd.retrans_ms.val

/-- The clock of the link in a call at `now`. -/
def callClock (now : U64) (link : lm.State) : Nat := max (min now.val (U64.max - 1)) link.now.val

/-- At `now` no test of an address is over, and a report that one is assigned waits for IP only if `owed`. -/
structure TestsRest (now : U64) (owed : Prop) (link : lm.State) : Prop where
  ready : LinkReady link
  tested : Tested link (callClock now link)
  told : ∀ address, AssignedOwed link address → owed

namespace TestsRest

/-- A step that leaves the tests and queues no such report. -/
theorem step (rests : TestsRest now owed a) (step : TellsNone a b) : TestsRest now owed b := by
  have same := step.tests
  simp only [testParts, Prod.mk.injEq] at same
  obtain ⟨clock, rows, count, retrans, -⟩ := same
  refine ⟨step.kept.ready rests.ready, ?_, fun address told => rests.told address (step.assigned rests.ready told)⟩
  unfold Tested callClock
  rw [clock, rows, count, retrans]
  exact rests.tested

/-- A step that writes neither the state of Neighbor Discovery nor what is queued. -/
theorem unread (rests : TestsRest now owed a) (parts : readyParts b = readyParts a := by exact rfl)
    (clock : b.now = a.now := by exact rfl) (queue : b.owed_up = a.owed_up := by exact rfl) : TestsRest now owed b := by
  refine ⟨rests.ready.unread parts, ?_, fun address told => rests.told address ?_⟩ <;>
    simp only [readyParts, Prod.mk.injEq, tablePlaces] at parts
  · unfold Tested callClock
    simp only [clock, parts]
    exact rests.tested
  · unfold AssignedOwed toldUp at told ⊢
    simpa only [queue, parts] using told

theorem unread_keeps {changed : List LinkRecord.Part} (rests : TestsRest now owed a)
    (keeps : LinkRecord.Keeps changed a b)
    (places : tablePlaces b = tablePlaces a := by exact rfl)
    (apart : ∀ part ∈ [LinkRecord.Part.now, .ndOwn, .ndOwnLen, .ndRetransMs, .ndDadTransmits, .ndRandom, .ndNonces,
      .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .upwardNotices], part ∉ changed := by decide) :
    TestsRest now owed b :=
  rests.unread (by simp only [readyParts, keeps.nd_own (apart _ (by decide)), keeps.nd_own_len (apart _ (by decide)),
      keeps.nd_retrans_ms (apart _ (by decide)), keeps.nd_dad_transmits (apart _ (by decide)),
      keeps.nd_random (apart _ (by decide)), keeps.nd_nonces (apart _ (by decide)),
      keeps.owed_start (apart _ (by decide)), keeps.owed_len (apart _ (by decide)),
      keeps.owed_up_start (apart _ (by decide)), keeps.owed_up_len (apart _ (by decide)),
      keeps.upward_notices (apart _ (by decide)), places])
    (keeps.now (apart _ (by decide))) (keeps.owed_up (apart _ (by decide)))

theorem advance (rests : TestsRest now owed a) : TestsRest now owed (advancedLink a now) where
  ready := rests.ready.unread
  tested := by
    have clock : callClock now (advancedLink a now) = callClock now a := by
      unfold callClock advancedLink
      rw [advancedNow_val]
      omega
    rw [clock]
    exact rests.tested
  told := rests.told

/-- The timers leave the tests, in a call at `now`. -/
theorem timers_tell (rests : TestsRest now owed a) (reached : min now.val (U64.max - 1) ≤ a.now.val)
    (run : discovery.Link.timers lm.mem a a.now = ok b) : TellsNone a b :=
  .timers rests.ready (by
    have tested := rests.tested
    rwa [callClock, Nat.max_eq_right reached] at tested) run

theorem due_timers_tell (rests : TestsRest now owed a) (reached : min now.val (U64.max - 1) ≤ a.now.val)
    (run : (if a.now ≥ a.due then discovery.Link.timers lm.mem a a.now else ok a) = ok b) : TellsNone a b := by
  split at run
  · exact rests.timers_tell reached run
  · exact Library.ok_inj run ▸ .refl a

/-- One address of the host written, whose test is not over. -/
theorem own_written {i : Nat} {own new : nd.Own} (rests : TestsRest now owed a) (kept : StepKept a b)
    (keeps : LinkRecord.Keeps [.ndOwn, .due] a b) (read : a.nd.own.val[i]? = some own)
    (write : b.nd.own.val = a.nd.own.val.set i new)
    (waits : (own.state = .Tentative → own.dad.sent.val = 1 → callClock now a < own.last.val + a.nd.retrans_ms.val) →
      new.state = .Tentative → new.dad.sent.val = 1 → callClock now a < new.last.val + a.nd.retrans_ms.val) :
    TestsRest now owed b where
  ready := kept.ready rests.ready
  tested := by
    intro j inside row there
    unfold callClock
    rw [keeps.now, keeps.nd_retrans_ms]
    rw [keeps.nd_own_len] at inside
    rw [write] at there
    by_cases this : i = j
    · subst this
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1, Option.some.injEq] at there
      exact there ▸ waits (rests.tested _ inside _ read)
    · exact rests.tested _ inside _ ((List.getElem?_set_ne this).symm.trans there)
  told address told := rests.told address (show _ ∈ toldUp a from told_of_keeps keeps ▸ told)

end TestsRest

/-- What a step does to the tests of the host's addresses: it leaves them, or writes one, of the same address in the same
state, that is not over after it. -/
inductive TestsStep (now : U64) (a b : lm.State) : Prop
  | tells (step : TellsNone a b)
  | written {i : Nat} {own new : nd.Own} (kept : StepKept a b) (keeps : LinkRecord.Keeps [.ndOwn, .due] a b)
      (read : a.nd.own.val[i]? = some own) (write : b.nd.own.val = a.nd.own.val.set i new) (state : new.state = own.state)
      (named : new.address = own.address) (anycast : new.anycast = own.anycast)
      (waits : (own.state = .Tentative → own.dad.sent.val = 1 → callClock now a < own.last.val + a.nd.retrans_ms.val) →
        new.state = .Tentative → new.dad.sent.val = 1 → callClock now a < new.last.val + a.nd.retrans_ms.val)

namespace TestsRest

theorem tests_step (rests : TestsRest now owed a) (reached : min now.val (U64.max - 1) ≤ a.now.val)
    (step : QuietStep a b) : TestsStep now a b := by
  cases step with
  | due => exact .tells (.same rfl rfl)
  | timers run => exact .tells (rests.timers_tell reached run)
  | prune run =>
    rw [prune_owed_eq] at run
    obtain ⟨_, timers, expire⟩ := Library.bind_ok_inv run
    exact .tells ((rests.due_timers_tell reached timers).trans
      (.of_keeps (expire_anycast_owed_step_kept expire) (expire_anycast_owed_keeps_parts lm.mem expire)))
  | sending6 run => exact .tells (.sending6 run)
  | resolve6 run =>
    rcases resolve6_steps run with rfl | ⟨timed, timers, look⟩
    · exact .tells (.refl _)
    refine .tells ((rests.due_timers_tell reached timers).trans ?_)
    cases (resolve6_now_effect lm.mem _ _ _ _).mp look with
    | stays => exact .same rfl rfl
    | asks _ _ _ _ _ run => exact .apply6 run
  | writeNd run =>
    have kept := write_nd_ready_step_kept run
    cases write_nd_ready_steps run with
    | dad run =>
      obtain ⟨_, _, _, _, _, index, _, rfl⟩ := LinkLayerNdWire.emit_dad_own_update run
      obtain ⟨_, read, write⟩ := array_index_mut_bounds _ _ _ _ index
      refine .written kept (by frame_same) read (write _) rfl rfl rfl fun _ _ _ => ?_
      have := rests.ready.retrans
      unfold callClock
      dsimp only
      omega
    | ns run =>
      obtain ⟨_, _, _, _, _, keeps⟩ := emit_ns_row run
      exact .tells (.of_keeps kept keeps)
    | rs run => exact .tells (.of_keeps kept (emit_rs_keeps_parts run))
    | none => exact .tells (.refl a)
  | popOwed run => exact .tells (.of_keeps (pop_owed_step_kept run) (pop_owed_keeps_parts lm.mem run))
  | dadRefused run =>
    obtain ⟨_, _, read, write, keeps⟩ := dad_refused_row run
    exact .written (dad_refused_step_kept run) keeps read write rfl rfl rfl id

theorem quiet_step (rests : TestsRest now owed a) (reached : min now.val (U64.max - 1) ≤ a.now.val)
    (step : QuietStep a b) : TestsRest now owed b := by
  cases rests.tests_step reached step with
  | tells step => exact rests.step step
  | written kept keeps read write _ _ _ waits => exact rests.own_written kept keeps read write waits

/-- The lookups of ARP report only that a station is unreachable. -/
theorem fail_due_arp {t : U64} (rests : TestsRest now owed a) (run : Link.fail_due_arp lm.mem a t = ok b) :
    TestsRest now owed b := by
  obtain ⟨_, _, read, scan⟩ := fail_due_arp_read a t rests.ready.owed_up_start rests.ready.owed_up_len
  obtain rfl := Library.ok_inj (read.symm.trans run)
  suffices kept : Tested _ (callClock now _) ∧ ∀ address, AssignedOwed _ address → owed from
    ⟨fail_due_arp_ready rests.ready run, kept.1, kept.2⟩
  replace rests := And.intro rests.tested rests.told
  clear read run
  generalize 0 = place at scan
  induction scan with
  | done => exact rests
  | skip _ _ _ ih => exact ih rests
  | expire update _ ih =>
    refine ih ⟨?_, fun address told => rests.2 address ?_⟩
    · rw [update.fields]
      exact rests.1
    · unfold AssignedOwed toldUp at told ⊢
      rw [update.queue, List.mem_append, List.mem_singleton] at told
      exact told.resolve_right nofun

end TestsRest

/-- Every step of the sending side keeps it. -/
theorem testsRestKeeper : SendKeeper (lm := lm) now (TestsRest now owed) where
  advance := .advance
  dfs rests ran := by
    cases (destination_for_send_effect lm.mem _ _ _).mp ran with
    | kept => exact rests
    | remembered _ _ remember =>
      cases (remember_neighbour_effect lm.mem _ _ _).mp remember
      exact rests.unread
  step reached rests step := by
    cases step with
    | quiet step => exact rests.quiet_step reached step
    | resolve4 run =>
      rcases resolve4_due_split run with rfl | ⟨s1, due, keeps⟩
      · exact rests
      · cases due with
        | skip => exact rests.unread_keeps keeps (resolve4_places run)
        | fail _ r =>
          exact (rests.fail_due_arp r).unread_keeps keeps
            ((resolve4_places run).trans (fail_due_arp_places r).symm)
    | requestHeader run =>
      cases (request_header_effect lm.mem _ _ _).mp run with
      | early => exact rests
      | scanned _ failed scan =>
        have rests := rests.fail_due_arp failed
        rw [scan.frame]
        exact rests.unread
    | writeRequest run =>
      obtain ⟨at_, count, -, -, same, other⟩ := write_request_effect lm.mem run
      by_cases last : at_ = count
      · exact same last ▸ rests
      exact rests.unread_keeps (other last).keeps (write_request_places run)
    | failDueArp _ _ run => exact rests.fail_due_arp run

/-- With no timer due, no test is over. -/
theorem tested_of_early {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c a q) {t : Nat}
    (early : t < a.due.val) : Tested a t := by
  intro i inside own read tentative sent
  have due := inv.due_bound.2.1 i inside own read tentative
  have deadline := (inv.own_dad_inv i inside own read tentative).sent_once sent
  have := deadline.2.2
  unfold activeAt at this
  omega

/-- With no timer due, every test ends less than RetransTimer after the clock. -/
theorem test_ends_soon {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c a q) {t i : Nat}
    {own : nd.Own} (upTo : a.now.val ≤ t) (early : t < a.due.val) (inside : i < a.nd.own_len.val)
    (read : a.nd.own.val[i]? = some own) (tentative : own.state = .Tentative) :
    t < a.now.val + a.nd.retrans_ms.val := by
  have due := early.trans_le (inv.due_bound.2.1 i inside own read tentative)
  have test := inv.own_dad_inv i inside own read tentative
  have refused := (inv.own_refused_inv i inside own read tentative).2
  have started := test.started_le
  obtain none_ | once : own.dad.sent.val = 0 ∨ own.dad.sent.val = 1 := by have := test.sent_le; omega
  · rw [(test.unsent none_).2] at due
    have ends := due.trans_le (activeAt_le _)
    unfold ownRetryAt at ends
    cases is : own.refused with
    | Never => simp only [is] at ends; omega
    | At at_ => have := refused at_ is; simp only [is] at ends; omega
  · obtain ⟨-, last, deadline⟩ := test.sent_once once
    have := (deadline ▸ due).trans_le (activeAt_le _)
    omega

namespace TestsRest

variable {answer : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}

/-- A `pull` that hands up a notice, or finds none after its passes, from what the timers left. The notice handed up is no
longer queued, and the report that may take its place is of a router. -/
private theorem owed_pulled (timed : ∀ timed swept, Swept lm.mem a now timed swept → TestsRest now owed timed)
    (run : Link.pull_owed lm.mem a now = ok (answer, b)) : TestsRest now owed b := by
  have swept {mid swept : lm.State} (passes : Swept lm.mem a now mid swept) : TestsRest now owed swept := by
    have rests := timed _ _ passes
    have arp := passes.arp
    split at arp
    · exact rests.fail_due_arp arp
    · exact Library.ok_inj arp ▸ rests
  cases (pull_owed_effect lm.mem _ _ _ _).mp run with
  | nothing passes => exact swept passes
  | up =>
    obtain ⟨_, _, _, popped, passes, -, took, tells, -⟩ := pull_owed_up run
    have rests := swept passes
    obtain ⟨parts, told, ready⟩ := took rests.ready
    refine TestsRest.step ⟨ready, ?_, fun address owed => rests.told address ?_⟩ tells
    · rw [parts]; exact rests.tested
    · exact show _ ∈ toldUp _ from told ▸ .tail _ owed

/-- **A `pull` leaves no test over at its time.** The clock of the link may be behind the one its rules have. -/
theorem of_pull {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {clock : U64} (ready : LinkReady a)
    (inv : StateInv c { a with now := clock } q) (behind : a.now.val ≤ clock.val)
    (reached : clock.val ≤ min now.val (U64.max - 1)) (run : lm.takes.pull a now = ok (answer, b)) :
    TestsRest now True b := by
  have at_ : callClock now a = min now.val (U64.max - 1) := by unfold callClock; omega
  by_cases quiet : Quiet a now
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans run)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at quiet
    have early : now.val < a.due.val := quiet.1.2
    exact ⟨ready, at_ ▸ tested_of_early inv (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) early), fun _ _ => trivial⟩
  refine owed_pulled (fun timed swept passes => ?_) ((pull_busy lm.mem quiet).symm.trans run)
  have moved : (advancedLink a now).now.val = min now.val (U64.max - 1) := by
    unfold advancedLink
    rw [advancedNow_val]
    exact at_
  have inv := inv.tick (advancedLink a now).now (moved ▸ reached)
  have timers := passes.timers
  split at timers
  · obtain ⟨_, _, _, post⟩ := LinkLayerNdBridge.timers_quiescent_full inv
    obtain rfl := Library.ok_inj (post.run.symm.trans timers)
    refine ⟨(timers_step_kept timers).ready ready.unread, ?_, fun _ _ => trivial⟩
    unfold callClock
    rw [Nat.max_eq_right (by rw [post.now_eq]; exact moved.ge)]
    exact post.quiescent.1
  · rename_i early
    obtain rfl := Library.ok_inj timers
    refine ⟨ready.unread, ?_, fun _ _ => trivial⟩
    rw [show callClock now (advancedLink a now) = (advancedLink a now).now.val from Nat.max_eq_right moved.ge]
    exact tested_of_early inv (Nat.lt_of_not_le early)

/-- A link that tests no address. -/
theorem of_untested (ready : LinkReady a)
    (none_ : ∀ i < a.nd.own_len.val, ∀ own, a.nd.own.val[i]? = some own → own.state = .Assigned) :
    TestsRest now True a :=
  ⟨ready, fun i inside own read tentative => absurd ((none_ i inside own read).symm.trans tentative) nofun,
    fun _ _ => trivial⟩

/-- Once nothing is queued, no address is reported. -/
theorem emptied (rests : TestsRest now owed a) (empty : a.owed_up_len = 0#usize) : TestsRest now False a :=
  ⟨rests.ready, rests.tested, fun _ told => by
    unfold AssignedOwed toldUp ringElems at told
    rw [empty] at told
    exact List.not_mem_nil told⟩

/-! ## The calls to send, and later pulls, at the same time -/

theorem pull (rests : TestsRest now owed a) (run : lm.takes.pull a now = ok (answer, b)) : TestsRest now owed b := by
  by_cases quiet : Quiet a now
  · exact (Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans run)).2 ▸ rests
  · exact owed_pulled
      (fun _ _ passes => rests.advance.step (rests.advance.due_timers_tell (advancedLink_reaches a now) passes.timers))
      ((pull_busy lm.mem quiet).symm.trans run)

theorem header {request answer} (rests : TestsRest now owed a) (run : lm.layer.header a request = ok (answer, b)) :
    TestsRest now owed b := by
  rw [header_frame lm.mem run]
  exact rests.unread

theorem send_to {request answer} (rests : TestsRest now owed a) (run : Link.send_to lm.mem a request = ok (answer, b)) :
    TestsRest now owed b :=
  rests.header (header_of_send_to lm.mem _ _ _ _ run).choose_spec

variable {out out' : Slice U8}

theorem advanced (rests : TestsRest now owed a) (run : Link.advance lm.mem a now = ok b) : TestsRest now owed b :=
  (testsRestKeeper.start rests run).holds

theorem prepare {answer} (rests : TestsRest now owed a) (run : lm.layer.prepare a now = ok (answer, b)) :
    TestsRest now owed b :=
  prepare_preserves testsRestKeeper rests run

theorem emit (rests : TestsRest now owed a) (run : lm.layer.emit a now out = ok (b, out')) : TestsRest now owed b :=
  emit_preserves testsRestKeeper rests run

theorem want {request} (rests : TestsRest now owed a) (run : lm.layer.want a now request = ok b) :
    TestsRest now owed b :=
  want_preserves testsRestKeeper rests run

theorem want_retry {request answer} (rests : TestsRest now owed a)
    (run : lm.layer.want_retry a now request = ok (answer, b)) : TestsRest now owed b :=
  rests.want (want_of_want_retry lm.mem run)

theorem wrap {request} (rests : TestsRest now owed a) (run : lm.layer.wrap a now request out = ok (b, out')) :
    TestsRest now owed b :=
  wrap_preserves testsRestKeeper rests run

theorem wrap_resolved {request mac} (rests : TestsRest now owed a)
    (run : Link.wrap_resolved lm.mem a now request mac out = ok (b, out')) : TestsRest now owed b :=
  wrap_resolved_preserves testsRestKeeper rests run

end TestsRest

/-- A `pull` that hands nothing up leaves nothing queued. -/
theorem pulled_empty (run : lm.takes.pull a now = ok (.Nothing, b)) : b.owed_up_len = 0#usize := by
  rcases pull_nothing_read lm.mem a now run with ⟨empty, _, rfl⟩ | owed
  · exact empty
  · cases (pull_owed_effect lm.mem _ _ _ _).mp owed with
    | nothing _ empty => exact empty

end LinkLayerTop
