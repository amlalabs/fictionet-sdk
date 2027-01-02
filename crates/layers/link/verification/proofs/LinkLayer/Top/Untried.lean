import LinkLayer.Top.StateReads
import LinkLayer.Top.StationKept
import LinkLayer.Top.ToldAll

/-! # An IPv6 address that Link has sent no probe for is not assigned

`Untried address s`: on Ethernet, `s` holds `address` only as one whose test has sent nothing yet (RFC 4862 5.4). The calls
that set Link's addresses keep that, and so does a pull: the end of a test needs a probe. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerForm LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {a b : lm.State} {address : U128} {now : U64}

/-- Link on Ethernet, with no probe sent for `address` if it holds it. -/
structure Untried (address : U128) (link : lm.State) : Prop where
  called : LinkCalled .DEFAULT False link
  ethernet : link.medium = .Ethernet
  unsent : ∀ own ∈ givenOwn link, own.address = address → own.state = .Tentative ∧ own.dad.sent.val = 0

namespace Untried

theorem of_absent (called : LinkCalled .DEFAULT False a) (ethernet : a.medium = .Ethernet)
    (absent : ∀ own ∈ givenOwn a, own.address ≠ address) : Untried address a :=
  ⟨called, ethernet, fun own held is => absurd is (absent own held)⟩

theorem not_assigned (untried : Untried address a) {own : nd.Own} (held : own ∈ givenOwn a) (is : own.address = address) :
    own.state ≠ .Assigned := by
  rw [(untried.unsent own held is).1]
  nofun

theorem address4 {asked} (untried : Untried address a) (ran : Link.address4 lm.mem a asked = ok b) : Untried address b := by
  have keeps := address4_keeps_parts lm.mem ran
  refine ⟨untried.called.address4 ran, (keeps.medium (by decide)).trans untried.ethernet, ?_⟩
  rw [givenOwn, keeps.nd (by decide)]
  exact untried.unsent

theorem set_ipv4_broadcasts {addresses} (untried : Untried address a)
    (ran : Link.set_ipv4_broadcasts lm.mem a addresses = ok b) : Untried address b := by
  have called := untried.called.set_ipv4_broadcasts ran
  rw [set_ipv4_broadcasts_frame ran] at called ⊢
  exact ⟨called, untried.ethernet, untried.unsent⟩

theorem request {asked} (untried : Untried address a) (plain : Plain asked)
    (ran : discovery.Link.request lm.mem a now asked = ok b) : Untried address b := by
  refine ⟨untried.called.request ran, (StationLater.request ran).medium.trans untried.ethernet, fun own held is => ?_⟩
  obtain ⟨_, again, rows⟩ := untried.called.requested now asked
  obtain rfl := Library.ok_inj (ran.symm.trans again)
  cases asked with
  | Withdraw =>
    rw [givenOwn, rows.rows] at held
    exact untried.unsent own (List.mem_of_mem_filter held) is
  | Install _ anycast preferred valid =>
    obtain rfl := plain _ _ _ _ rfl
    cases preferred <;> cases valid
    case none.none =>
      rcases rows.rows with ⟨-, -, row, ⟨-, -, new⟩, same⟩ | ⟨-, same⟩ <;> rw [givenOwn, same] at held
      · rw [untried.ethernet] at new
        rcases List.mem_append.mp held with held | held
        · exact untried.unsent own (List.mem_of_mem_filter held) is
        · exact List.mem_singleton.mp held ▸ new
      · exact untried.unsent own held is
    all_goals
      rw [show b = a from rows] at held
      exact untried.unsent own held is

end Untried

/-- One timer. -/
private theorem unsent_timer (ready : LinkReady a)
    (unsent : ∀ own ∈ givenOwn a, own.address = address → own.state = .Tentative ∧ own.dad.sent.val = 0)
    (step : TimerStep now a b) : ∀ own ∈ givenOwn b, own.address = address → own.state = .Tentative ∧ own.dad.sent.val = 0 := by
  have still (tests : testParts b = testParts a) : ∀ own ∈ givenOwn b, own.address = address → own.state = .Tentative ∧ own.dad.sent.val = 0 := by
    simp only [testParts, Prod.mk.injEq] at tests
    rw [givenOwn, tests.2.1, tests.2.2.1]
    exact unsent
  cases step with
  | @dad at_ row _ inside read tentative run =>
    cases (dad_timer_effect read).mp run with
    | waits => exact unsent
    | ends test owe =>
      obtain ⟨_, ran, over⟩ := LinkNdHostRfc.dad_done_once a.nd.retrans_ms _ now _
      rw [ready.dad_transmits] at test
      obtain ⟨sent, -⟩ := over.mp (Library.ok_inj (ran.symm.trans test))
      have other : row.address ≠ address := fun is => by
        have := (unsent row (List.mem_of_getElem? ((List.getElem?_take_of_lt inside).trans read)) is).2
        omega
      intro own held is
      have written : own ∈ (givenOwn a).set at_.val (assignedRow row) := by
        rwa [givenOwn, (queue_up_keeps_parts lm.mem ((owe_up_run lm.mem).mp owe)).nd (by decide), assignOwn, Array.set_val_eq, List.take_set] at held
      exact (List.mem_or_eq_of_mem_set written).elim (unsent own · is) fun same => by subst same; exact (other is).elim
  | neighbour _ _ timer run =>
    refine still (TellsNone.trans ?_ (.unsendable6 run)).tests
    rcases timer with rfl | ⟨-, timer⟩
    exacts [.refl _, .neighbour_timer timer]
  | router _ _ _ _ drop run =>
    have tells : TellsNone a b := (TellsNone.routers_changed run).after (by rw [drop_router_frame lm.mem drop]; rfl) rfl
      (by rw [drop_router_frame lm.mem drop]; rfl)
    exact still tells.tests
  | due => exact unsent

private theorem unsent_timers (ready : LinkReady a)
    (unsent : ∀ own ∈ givenOwn a, own.address = address → own.state = .Tentative ∧ own.dad.sent.val = 0)
    (run : discovery.Link.timers lm.mem a now = ok b) : ∀ own ∈ givenOwn b, own.address = address → own.state = .Tentative ∧ own.dad.sent.val = 0 := by
  have walk := timers_walk run
  clear run
  suffices LinkReady b ∧ ∀ own ∈ givenOwn b, own.address = address → own.state = .Tentative ∧ own.dad.sent.val = 0
    from this.2
  induction walk with
  | refl => exact ⟨ready, unsent⟩
  | tail _ step before => exact ⟨step.step_kept.ready before.1, unsent_timer before.1 before.2 step⟩

theorem Untried.pull {answer} (untried : Untried address a) (run : lm.takes.pull a now = ok (answer, b)) :
    Untried address b := by
  refine ⟨untried.called.pull run, (StationLater.pull run).medium.trans untried.ethernet, ?_⟩
  by_cases quiet : Quiet a now
  · cases (Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans run)).2
    exact untried.unsent
  have swept {mid swept : lm.State} (passes : Swept lm.mem a now mid swept) :
      ∀ own ∈ givenOwn swept, own.address = address → own.state = .Tentative ∧ own.dad.sent.val = 0 := by
    have kept : swept.nd = mid.nd := by
      have arp := passes.arp
      split at arp
      · exact (fail_due_arp_keeps_parts lm.mem arp).nd
      · rw [Library.ok_inj arp]
    rw [givenOwn, kept]
    have timers := passes.timers
    split at timers
    · exact unsent_timers (a := advancedLink a now) untried.called.ready.1.unread untried.unsent timers
    · exact Library.ok_inj timers ▸ untried.unsent
  cases (pull_owed_effect lm.mem _ _ _ _).mp ((pull_busy lm.mem quiet).symm.trans run) with
  | nothing passes => exact swept passes
  | up =>
    obtain ⟨_, _, _, _, passes, -, -, tells, -, -, nd, -⟩ := pull_owed_up ((pull_busy lm.mem quiet).symm.trans run)
    have same := tells.tests
    simp only [testParts, Prod.mk.injEq] at same
    rw [givenOwn, same.2.1, same.2.2.1, nd]
    exact swept passes

#print axioms Untried.request
#print axioms Untried.pull

end LinkLayerTop
