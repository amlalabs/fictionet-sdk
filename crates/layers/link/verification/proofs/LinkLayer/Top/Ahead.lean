import LinkLayer.Top.Given6
import LinkLayer.Top.Form.BareIp.Meets
import LinkLayer.Top.Form.DisabledV6.Pull
import LinkLayer.Top.Form.Ethernet.Rel
import LinkLayer.Top.Form.StartTick
import LinkLayer.Top.Nd.Bridge

/-! # No deadline of Neighbor Discovery has passed

`Ahead c₀ l t`: at every state the rules reach by the history `l`, nothing is overdue at `t`, whatever slack the
timers have and whatever the device put off, and also when an earlier deadline was missed. It holds at the next time
after a `prepare` that has nothing to send (`LinkConfigRel.ahead_of_prepare`), also when packets were taken from
above after it in the same millisecond (`LinkLayer.Top.TimersRest`), and at every time up to the one the link asks
to be woken at (`LinkConfigRel.ahead_of_wake`). The first and the last ask that the device put
nothing off at the link's time.

The link drops an answer for an anycast address that it could not send in its second. The rules then owe it
for ever, so here no anycast address was asked for (`NoAnycast`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerProgress LinkDriven

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s s' : lm.State} {l l' : List LinkConfigEv} {h h' : LinkCrossed}
  {cs : LinkConfigState} {t : Nat} {read : (Nat → Option Bool) → Nat → Option Bool}

/-- At every state the rules reach by the history `l`, nothing is overdue at `t`, whatever slack the timers have, when
`read` gives what the device put off from what is on record. -/
def AheadBy (read : (Nat → Option Bool) → Nat → Option Bool) (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv)
    (t : Nat) : Prop :=
  ∀ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs →
    ∀ slack : Nat, ¬ ({ cs.state.nd with deferrals := read cs.state.nd.deferrals } : _root_.Link.Calls.NdState).Overdue
      { effectiveConfig c₀ cs with timerSlack := slack } t

/-- The same whatever the device put off. -/
def Ahead (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) (t : Nat) : Prop :=
  ∀ deferrals, AheadBy (fun _ => deferrals) c₀ l t

theorem Ahead.by_ {read : (Nat → Option Bool) → Nat → Option Bool} (ahead : Ahead c₀ l t) : AheadBy read c₀ l t :=
  fun cs => ahead (read cs.state.nd.deferrals) cs

/-- The event asks for an anycast address. -/
def asksAnycast : LinkConfigEv → Bool
  | .directRequest6 _ (.install _ anycast _ _) _ _ | .normal (.request _ (.install _ anycast _ _) _ _) => anycast
  | _ => false

def NoAnycast (l : List LinkConfigEv) : Prop := ∀ e ∈ l, asksAnycast e = false

/-- An interface that was asked for no anycast address has none. -/
theorem NoAnycast.own (none_ : NoAnycast l)
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    ∀ o ∈ cs.state.nd.own, o.anycast = false := by
  suffices all : ∀ p ∈ cs.state.nd.own.map addressKind, p.2 = false from
    fun o member => all _ (List.mem_map_of_mem member)
  induction runs with
  | nil start => subst start; intro p found; cases found
  | @snoc past before _ ev _ step ih =>
    have before_ := ih fun e member => none_ e (List.mem_append_left _ member)
    have asked := none_ ev (by simp)
    have requested : ∀ {c : _root_.Link.Calls.Config} {q' : _root_.Link.Calls.State} {time rq own reports},
        _root_.Link.Calls.Step c before.state (.request time rq own reports) q' →
        (∀ b anycast preferred valid, rq = .install b anycast preferred valid → anycast = false) →
        ∀ p ∈ q'.nd.own.map addressKind, p.2 = false := by
      intro c q' time rq own reports step plain p found
      rcases given_of_request step found with ⟨b, preferred, valid, eq⟩ | old
      · exact plain _ _ _ _ eq
      · exact before_ p old
    cases ev with
    | normal e =>
      by_cases request : ∃ time rq own reports, e = .request time rq own reports
      · obtain ⟨time, rq, own, reports, rfl⟩ := request
        exact requested step.1 (by rintro b anycast preferred valid rfl; exact asked)
      · exact fun p found => before_ p ((owned_of_step step.1
          fun time rq own reports eq => request ⟨time, rq, own, reports, eq⟩).own.source p found)
    | directAddress4 _ => exact fun p found => before_ p ((owned_of_step step.1 (by simp)).own.source p found)
    | directRequest6 _ _ _ _ => exact requested step.1 (by rintro b anycast preferred valid rfl; exact asked)
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [step]; exact before_
    | directLearn4 _ _ _ => rw [step.2]; exact before_

/-- One state of the history speaks for all. -/
theorem ahead_of_run (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (ahead : ∀ slack : Nat,
      ¬ ({ cs.state.nd with deferrals := read cs.state.nd.deferrals } : _root_.Link.Calls.NdState).Overdue
        { effectiveConfig c₀ cs with timerSlack := slack } t) : AheadBy read c₀ l t := by
  intro cs' runs' slack overdue
  obtain ⟨settings, agree⟩ := linkConfigRuns_agree runs runs'
  have same : effectiveConfig c₀ cs' = effectiveConfig c₀ cs := by simp only [effectiveConfig, settings.1, settings.2]
  rw [same] at overdue
  have moved : StateAgree { cs.state with nd := { cs.state.nd with deferrals := read cs.state.nd.deferrals } }
      { cs'.state with nd := { cs'.state.nd with deferrals := read cs'.state.nd.deferrals } } :=
    { agree with deferrals_eq := congrArg read agree.deferrals_eq }
  exact ahead slack ((moved.overdue_iff t).mpr overdue)

theorem ahead_of (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (timers : ¬ TimerPassed (effectiveConfig c₀ cs) cs.state.nd t) (answers : ¬ AnswerPassed cs.state.nd t) :
    Ahead c₀ l t :=
  fun _ => ahead_of_run runs fun _ overdue => (passed_of_overdue_under overdue).elim timers answers

/-- What is ahead for a history is ahead for the one without the ticks a link starts with. -/
theorem AheadBy.left_out {start : List LinkConfigEv} (ahead : AheadBy read c₀ (start ++ l) t) (ticks : OnlyTicks start)
    (late : TaughtLate c₀ l) (allowed : (linkConfigRfc c₀).Allowed (start ++ l)) : AheadBy read c₀ l t := by
  obtain ⟨cs, runs⟩ := allowed
  obtain ⟨cs', runs', rfl | ⟨-, -, -, unused, -⟩⟩ := ticks_left_out ticks late runs
  · exact ahead_of_run runs' (ahead _ runs)
  · refine ahead_of_run runs' fun _ => ?_
    rw [unused]
    exact start_not_overdue _ _ t

/-- With no row's deadline reached, nothing is overdue at the next time. -/
theorem LinkConfigRel.ahead_of_quiet (rel : LinkConfigRel c₀ s l h) (rows : LinkLayerNdCore.RowsQuiet s)
    (none_ : NoAnycast l) : Ahead c₀ l (s.now.val + 1) := by
  obtain ⟨cs, body⟩ := rel
  exact ahead_of body.runs (LinkLayerWakeProgress.timers_ahead_of_raw_quiet body.inv rows)
    (no_answer_of_no_anycast (none_.own body.runs))

/-- A `prepare` that has nothing to send, with nothing put off, leaves no row whose deadline is reached. -/
theorem LinkConfigRel.quiet_of_prepare {now : U64} (before : LinkConfigRel c₀ s l h)
    (run : lm.layer.prepare s now = ok (none, s'))
    (free : LinkEffect.deferredAt s'.deferred s'.now = false) : LinkLayerNdCore.RowsQuiet s' := by
  obtain ⟨cs, body⟩ := before
  rcases LinkLayerWakeProgress.prepare_none_cases body.inv body.cap_fresh.1 run with ⟨held, -⟩ | ⟨-, -, rows⟩
  · rw [held] at free
    simp [LinkEffect.deferredAt] at free
  · exact rows

/-- After a `prepare` that has nothing to send, nothing is overdue at the next time. -/
theorem LinkConfigRel.ahead_of_prepare {now : U64} (before : LinkConfigRel c₀ s l h)
    (run : lm.layer.prepare s now = ok (none, s')) (after : LinkConfigRel c₀ s' l' h')
    (free : LinkEffect.deferredAt s'.deferred s'.now = false) (none_ : NoAnycast l') :
    Ahead c₀ l' (s'.now.val + 1) :=
  after.ahead_of_quiet (before.quiet_of_prepare run free) none_

/-- Nothing is overdue at any time up to the one the link asks to be woken at. -/
theorem LinkConfigRel.ahead_of_wake {w : U64} (rel : LinkConfigRel c₀ s l h) (wakes : lm.layer.wake s = ok w)
    (free : LinkEffect.deferredAt s.deferred s.now = false) (none_ : NoAnycast l)
    (pos : 0 < t) (le : w.val = U64.max ∨ t ≤ w.val) : Ahead c₀ l t := by
  obtain ⟨cs, body⟩ := rel
  have plain : w = LinkEffect.plainWake s :=
    (Library.ok_inj ((LinkEffect.wake_plain lm.mem s free).symm.trans wakes)).symm
  exact ahead_of body.runs (wake_before_timers body.inv plain pos le).2
    (no_answer_of_no_anycast (none_.own body.runs))

/-- Without IPv6 nothing is ever overdue. -/
theorem DisabledV6EthConfigRel.ahead (rel : DisabledV6EthConfigRel c₀ s l h) : Ahead c₀ l t := by
  obtain ⟨cs, body⟩ := rel
  intro _ cs' runs' _ overdue
  have off := (linkConfigRuns_agree body.runs runs').2.ipv6Disabled_eq
  rw [body.inv.q_ipv6_disabled] at off
  exact absurd overdue.1 (by change ¬ cs'.state.nd.ipv6Disabled = false; rw [← off]; decide)

/-- On bare IP nothing is ever overdue: no address is tested, and no neighbor asked for. -/
theorem BareIpLogRel.ahead {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) : Ahead c₀ l t := by
  obtain ⟨cs, body⟩ := rel
  have inv := body.inv
  refine ahead_of body.runs ?_ ?_
  · rintro (⟨a, d, test, -⟩ | ⟨a, en, found, -⟩ | ⟨a, act, owed, -⟩ | ⟨a, d, router, -⟩)
    · obtain ⟨o, member, -, status⟩ := mem_of_test test
      rw [inv.own_eq] at member
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp member
      cases status
    · rw [inv.nd_cache_none] at found; cases found
    · rw [inv.nd_owedNs_nil] at owed; cases owed
    · rw [inv.nd_routers_none] at router; cases router
  · rintro ⟨sol, owed, -⟩
    rw [inv.nd_owedNa_nil] at owed; cases owed

end LinkLayerForm
