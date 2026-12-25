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
above after it in the same millisecond (`LinkConfigRel.quiet_of_prepare`, then `LinkConfigRel.quiet_of_wrap` for
each packet, then `LinkConfigRel.ahead_of_quiet`), and at every time up to the one the link asks to be woken at
(`LinkConfigRel.ahead_of_wake`). The first and the last ask that the device put nothing off at the link's time.

The link drops an answer for an anycast address that it could not send in its second. The rules then owe it
for ever, so here no anycast address was asked for (`NoAnycast`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerProgress LinkDriven

set_option autoImplicit false

namespace LinkLayerForm

variable {c₀ : _root_.Link.Calls.Config} {s s' : ArrayLink} {l l' : List LinkConfigEv} {h h' : LinkCrossed}
  {cs : LinkConfigState} {t : Nat}

def Ahead (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) (t : Nat) : Prop :=
  ∀ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs →
    ∀ (slack : Nat) (deferrals : Nat → Option Bool),
      ¬ ({ cs.state.nd with deferrals } : _root_.Link.Calls.NdState).Overdue
        { effectiveConfig c₀ cs with timerSlack := slack } t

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
    (ahead : ∀ (slack : Nat) (deferrals : Nat → Option Bool),
      ¬ ({ cs.state.nd with deferrals } : _root_.Link.Calls.NdState).Overdue
        { effectiveConfig c₀ cs with timerSlack := slack } t) : Ahead c₀ l t := by
  intro cs' runs' slack deferrals overdue
  obtain ⟨settings, agree⟩ := linkConfigRuns_agree runs runs'
  have same : effectiveConfig c₀ cs' = effectiveConfig c₀ cs := by simp only [effectiveConfig, settings.1, settings.2]
  rw [same] at overdue
  have moved : StateAgree { cs.state with nd := { cs.state.nd with deferrals } }
      { cs'.state with nd := { cs'.state.nd with deferrals } } := { agree with deferrals_eq := rfl }
  exact ahead slack deferrals ((moved.overdue_iff t).mpr overdue)

theorem ahead_of (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (timers : ¬ TimerPassed (effectiveConfig c₀ cs) cs.state.nd t) (answers : ¬ AnswerPassed cs.state.nd t) :
    Ahead c₀ l t :=
  ahead_of_run runs fun _ _ overdue => (passed_of_overdue_under overdue).elim timers answers

/-- What is ahead for a history is ahead for the one without the ticks a link starts with. -/
theorem Ahead.left_out {start : List LinkConfigEv} (ahead : Ahead c₀ (start ++ l) t) (ticks : OnlyTicks start)
    (late : TaughtLate c₀ l) (allowed : (linkConfigRfc c₀).Allowed (start ++ l)) : Ahead c₀ l t := by
  obtain ⟨cs, runs⟩ := allowed
  obtain ⟨cs', runs', rfl | ⟨-, -, -, unused, -⟩⟩ := ticks_left_out ticks late runs
  · exact ahead_of_run runs' (ahead _ runs)
  · refine ahead_of_run runs' fun slack deferrals => ?_
    rw [unused]
    exact start_not_overdue _ deferrals t

/-- With no row's deadline reached, nothing is overdue at the next time. -/
theorem LinkConfigRel.ahead_of_quiet (rel : LinkConfigRel c₀ s l h) (rows : LinkLayerNdCore.RowsQuiet s)
    (none_ : NoAnycast l) : Ahead c₀ l (s.now.val + 1) := by
  obtain ⟨cs, body⟩ := rel
  exact ahead_of body.runs (LinkLayerWakeProgress.timers_ahead_of_raw_quiet body.inv rows)
    (no_answer_of_no_anycast (none_.own body.runs))

/-- A `prepare` that has nothing to send, with nothing put off, leaves no row whose deadline is reached. -/
theorem LinkConfigRel.quiet_of_prepare {now : U64} (before : LinkConfigRel c₀ s l h)
    (run : linkLayer.prepare s now = ok (none, s')) (after : LinkConfigRel c₀ s' l' h')
    (free : LinkEffect.deferredAt s'.deferred s'.now = false) : LinkLayerNdCore.RowsQuiet s' := by
  obtain ⟨cs, body⟩ := before
  obtain ⟨cs', body'⟩ := after
  rcases LinkLayerWakeProgress.prepare_none_cases body.inv body.cap_fresh.1 body'.inv run with ⟨held, -⟩ | ⟨-, -, rows⟩
  · rw [held] at free
    simp [LinkEffect.deferredAt] at free
  · exact rows

/-- A packet taken from above at the link's time leaves it so: a neighbor whose entry was STALE, or
REACHABLE for too long, starts its DELAY now, and is probed 5 seconds later. -/
theorem LinkConfigRel.quiet_of_wrap {now : U64} {rq : fictionet_interface_packets.Frame U32}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} {prepared : ArrayLink} {out out' : Slice U8}
    (rel : LinkConfigRel c₀ s l h) (rows : LinkLayerNdCore.RowsQuiet s)
    (header : linkLayer.header s rq = ok (.Now hd, prepared)) (same : now.val ≤ s.now.val)
    (room : hd.len.val ≤ out.length) (size : out.length - hd.len.val = rq.bytes.val)
    (run : linkLayer.wrap prepared now rq out = ok (s', out')) :
    LinkLayerNdCore.RowsQuiet s' ∧ s'.now = s.now := by
  obtain ⟨cs, body⟩ := rel
  have answer := LinkEffect.header_answer_of_ok Mem s prepared rq _ header
  obtain ⟨next, header', stable, frame, coherent⟩ := LinkLayerArp.header_from_run_stable s rq
    (LinkLayerArp.LinkCoherent.of_stateInv body.inv) _ ((LinkEffect.header_effect Mem s rq _).mp answer)
  obtain rfl : next = prepared := (Library.ok_pair_inj (header'.symm.trans header)).2
  have now_ : next.now = s.now := by rw [frame]
  have rows' : LinkLayerNdCore.RowsQuiet next := rows.unread (by rw [frame]; rfl)
  have inv : StateInv (effectiveConfig c₀ cs) next cs.state := by
    rw [frame]
    exact LinkLayerArp.stateInv_with_hint body.inv _ (by rwa [← frame])
  have answer' := LinkEffect.header_answer_of_ok Mem next next rq _ stable
  rw [← now_] at same ⊢
  cases hop : rq.next_hop with
  | V4 a =>
    obtain ⟨o, post⟩ := LinkLayerArp.header_v4_spec inv rq a hop
    obtain rfl := Library.ok_inj (post.run.symm.trans answer')
    obtain ⟨-, wraps⟩ := post.now_case _ rfl
    obtain ⟨s₁, out₁, _, run', kept, -⟩ := wraps now out room size
    obtain rfl := (Library.ok_pair_inj (run'.symm.trans run)).1
    exact ⟨rows'.unread (by rw [kept]; rfl), by rw [kept]⟩
  | V6 a =>
    obtain ⟨s₁, out₁, _, q₁, post⟩ := LinkLayerTop.wrap_v6_full inv rq a hop hd answer' now out room size
    obtain rfl := (Library.ok_pair_inj (post.run.symm.trans run)).1
    refine ⟨post.quiet same rows', UScalar.eq_of_val_eq ?_⟩
    rw [← post.inv.clock_eq, post.clock_eq]
    omega

/-- After a `prepare` that has nothing to send, nothing is overdue at the next time. -/
theorem LinkConfigRel.ahead_of_prepare {now : U64} (before : LinkConfigRel c₀ s l h)
    (run : linkLayer.prepare s now = ok (none, s')) (after : LinkConfigRel c₀ s' l' h')
    (free : LinkEffect.deferredAt s'.deferred s'.now = false) (none_ : NoAnycast l') :
    Ahead c₀ l' (s'.now.val + 1) :=
  after.ahead_of_quiet (before.quiet_of_prepare run after free) none_

/-- Nothing is overdue at any time up to the one the link asks to be woken at. -/
theorem LinkConfigRel.ahead_of_wake {w : U64} (rel : LinkConfigRel c₀ s l h) (wakes : linkLayer.wake s = ok w)
    (free : LinkEffect.deferredAt s.deferred s.now = false) (none_ : NoAnycast l)
    (pos : 0 < t) (le : w.val = U64.max ∨ t ≤ w.val) : Ahead c₀ l t := by
  obtain ⟨cs, body⟩ := rel
  have plain : w = LinkEffect.plainWake s :=
    (Library.ok_inj ((LinkEffect.wake_plain Mem s free).symm.trans wakes)).symm
  exact ahead_of body.runs (wake_before_timers body.inv plain pos le).2
    (no_answer_of_no_anycast (none_.own body.runs))

/-- Without IPv6 nothing is ever overdue. -/
theorem DisabledV6EthConfigRel.ahead (rel : DisabledV6EthConfigRel c₀ s l h) : Ahead c₀ l t := by
  obtain ⟨cs, body⟩ := rel
  intro cs' runs' slack deferrals overdue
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
