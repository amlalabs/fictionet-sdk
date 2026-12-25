import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Top.Form.Agree
import LinkLayer.Top.Form.Finish
import LinkLayer.Top.Form.Runs
import LinkLayer.Inv.State.NewTick.Step

/-! # The clock a link starts at

A link made at `t₀` milliseconds begins its history with `.tick t₀`. That event can be left out
(`ticks_left_out`): the history without it is one the rules allow. Once an event with a time has followed it
ends in the same state, so what binds the link in time is the same. Before that there is nothing to finish.

This needs that no pair is taught before the first timed event (`TaughtLate`). A taught pair is entered at the
clock of the link, so the history without the tick would enter it at zero (`taught_needs_tick`). -/

open Aeneas.Std Machines.Rfc

set_option autoImplicit false

namespace LinkLayerForm

variable {c₀ : _root_.Link.Calls.Config} {pre l : List LinkConfigEv} {e : LinkConfigEv} {cs : LinkConfigState}
  {t t₀ : Nat}

/-- The actual newly built link has no previous request time in any slot. -/
theorem new_no_arp_request (config : fictionet_layer_link.memory.Config)
    (arenas : LinkLayerState.ArrayArenas) (medium : fictionet_layer_link.Medium)
    (address : Array U8 6#usize) (sources : fictionet_layer_link.Sources) (mtu : U32)
    (link : LinkLayerState.ArrayLink)
    (run : fictionet_layer_link.Link.new LinkLayerState.Mem config arenas medium address sources mtu =
      Aeneas.Std.Result.ok (some link)) :
    ∀ row ∈ link.neighbours.val, row.asked = .Never := by
  intro row member
  rw [LinkLayerArp.link_new_rows config arenas medium address sources mtu link run] at member
  rw [List.eq_of_mem_replicate member, LinkEffect.no_neighbour_eq]

/-- An event at `t` reads the clock before it only to be no earlier. -/
private theorem step_at {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {ev : _root_.Link.Calls.Ev}
    (step : _root_.Link.Calls.Step c q ev q') (timed : (_root_.Link.Calls.rfc c₀).time ev = some t) {k : Nat}
    (le : k ≤ t) : _root_.Link.Calls.Step c (q.at k) ev q' := by
  cases ev with
  | station ev =>
    cases ev with
    | arp b f t' chk p =>
      cases timed
      obtain ⟨arp', m, ⟨received, recognized, hln, packet, -, adds, sender, eq⟩, rest⟩ := step
      exact ⟨arp', m, ⟨received, recognized, hln, packet, le, adds, sender, eq⟩, rest⟩
    | request t' target p r w =>
      cases timed
      obtain ⟨arp', m, ⟨-, own⟩, rest⟩ := step
      exact ⟨arp', m, ⟨le, own⟩, rest⟩
    | flush t' entry a =>
      cases timed
      obtain ⟨arp', m, ⟨-, own⟩, rest⟩ := step
      exact ⟨arp', m, ⟨le, own⟩, rest⟩
    | _ => cases timed
  | tick t' => cases timed; obtain ⟨-, rest⟩ := step; exact ⟨le, rest⟩
  | deviceRefusedOwn f dropped =>
    cases dropped with
    | keep | reply _ _ => cases timed
    | request t' target req r w =>
      cases timed
      obtain ⟨arp', m, ⟨-, own⟩, rest⟩ := step
      exact ⟨arp', m, ⟨le, own⟩, rest⟩
    | _ => cases timed; obtain ⟨-, rest⟩ := step; exact ⟨le, rest⟩
  | _ => first | (cases timed; done) | (cases timed; obtain ⟨-, rest⟩ := step; exact ⟨le, rest⟩)

/-- The state with the link's clock at `k`. -/
private def clocked (k : Nat) (cs : LinkConfigState) : LinkConfigState := { cs with state := cs.state.at k }

private theorem configStep_at {before : LinkConfigState} (step : LinkConfigStep c₀ before e cs)
    (timed : (linkConfigRfc c₀).time e = some t) {k : Nat} (le : k ≤ t) : LinkConfigStep c₀ (clocked k before) e cs := by
  cases e with
  | normal ev => exact ⟨step_at (c₀ := c₀) step.1 timed le, step.2⟩
  | directRequest6 t' rq own reports => exact ⟨step_at (c₀ := c₀) step.1 timed le, step.2⟩
  | _ => cases timed

/-- The event has a time. -/
def Timed (c₀ : _root_.Link.Calls.Config) (e : LinkConfigEv) : Prop := (linkConfigRfc c₀).time e ≠ none

/-- Each pair the caller teaches comes after an event with a time. -/
def TaughtLate (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) : Prop :=
  ∀ before address mac clock after, l = before ++ .directLearn4 address mac clock :: after →
    ∃ e ∈ before, Timed c₀ e

theorem TaughtLate.nil : TaughtLate c₀ [] := fun before _ _ _ _ is => by simp at is

theorem TaughtLate.left {l es : List LinkConfigEv} (late : TaughtLate c₀ (l ++ es)) : TaughtLate c₀ l :=
  fun before address mac clock after is => late before address mac clock (after ++ es) (by rw [is]; simp)

/-- One log goes after another. -/
theorem TaughtLate.append {es : List LinkConfigEv} (late : TaughtLate c₀ l) (more_ : TaughtLate c₀ es) :
    TaughtLate c₀ (l ++ es) := by
  intro before address mac clock after is
  rcases List.append_eq_append_iff.mp is with ⟨more, rfl, here⟩ | ⟨more, rfl, here⟩
  · obtain ⟨e, there, timed⟩ := more_ more address mac clock after here
    exact ⟨e, List.mem_append_right _ there, timed⟩
  · cases more with
    | nil =>
      obtain ⟨e, there, -⟩ := more_ [] address mac clock after here.symm
      cases there
    | cons first rest =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj here
      exact late before address mac clock rest rfl

/-- Events that teach no pair. -/
theorem TaughtLate.of_none (none_ : ∀ address mac clock, .directLearn4 address mac clock ∉ l) : TaughtLate c₀ l := by
  rintro before address mac clock after rfl
  exact absurd (List.mem_append_right before List.mem_cons_self) (none_ address mac clock)

/-- A pair taught after events that teach none, one of which has a time. -/
theorem TaughtLate.taught (none_ : ∀ address mac clock, .directLearn4 address mac clock ∉ l) (some_ : ∃ e ∈ l, Timed c₀ e)
    (address : Aeneas.Std.U32) (mac : Aeneas.Std.Array Aeneas.Std.U8 6#usize) (clock : Aeneas.Std.U64) :
    TaughtLate c₀ (l ++ [.directLearn4 address mac clock]) := by
  intro before address' mac' clock' after is
  rcases List.eq_nil_or_concat after with rfl | ⟨more, last, rfl⟩
  · obtain ⟨rfl, -⟩ := List.append_inj' is rfl
    exact some_
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at is
    obtain rfl := (List.append_inj' is rfl).1
    exact absurd (List.mem_append_right before List.mem_cons_self) (none_ address' mac' clock')

/-- What a link holds before the first event with a time: nothing is learned, owed or asked. -/
private structure Unused (c₀ : _root_.Link.Calls.Config) (cs : LinkConfigState) : Prop where
  table : cs.state.arp.table = []
  owed : cs.state.arp.owed = []
  unanswered : cs.state.arp.unanswered = []
  failed4 : cs.state.failed4 = []
  nd : cs.state.nd = (_root_.Link.Calls.State.initial c₀).nd

private theorem Unused.init : Unused c₀ (linkConfigInit c₀) := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem Unused.clocked (unused : Unused c₀ cs) (k : Nat) : Unused c₀ (clocked k cs) :=
  ⟨unused.table, unused.owed, unused.unanswered, unused.failed4, unused.nd⟩

/-- Nothing is left to do. -/
private theorem Unused.done (unused : Unused c₀ cs) : _root_.Link.Calls.Done (effectiveConfig c₀ cs) cs.state := by
  obtain ⟨table, owed, -, -, nd⟩ := unused
  refine ⟨⟨owed, by rw [show (cs.state.arp.table = []) from table]; simp⟩, by rw [nd]; rfl, by rw [nd]; rfl, fun _ => ?_⟩
  rw [nd]
  exact ⟨rfl, rfl, (fun _ there => nomatch there), (fun _ _ there => nomatch there), fun _ => rfl, rfl, rfl⟩

/-- Nothing is left to do, at any time. -/
private theorem Unused.finishes (unused : Unused c₀ cs) (t : Nat) : Finishes c₀ cs t :=
  ⟨[], cs.state, (fun _ there => nomatch there), (fun _ there => nomatch there), .nil rfl, unused.done⟩

/-- Link's own event with no time leaves an unused link unused, and moves with its clock. -/
private theorem calls_untimed {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {ev : _root_.Link.Calls.Ev}
    (table : q.arp.table = []) (owed : q.arp.owed = []) (unanswered : q.arp.unanswered = []) (failed4 : q.failed4 = [])
    (nd : q.nd = (_root_.Link.Calls.State.initial c₀).nd) (step : _root_.Link.Calls.Step c q ev q')
    (untimed : (_root_.Link.Calls.rfc c₀).time ev = none) :
    (q'.arp = q.arp ∧ q'.failed4 = q.failed4 ∧ q'.nd = q.nd) ∧
      ∀ k, _root_.Link.Calls.Step c (q.at k) ev (q'.at k) := by
  cases ev with
  | station ev =>
    obtain ⟨arp', m, own, missed, rfl, hands, bare⟩ := step
    cases ev with
    | arp _ _ _ _ _ | request _ _ _ _ _ | flush _ _ _ => cases untimed
    | bad _ _ | taken =>
      cases missed
      first
        | (obtain ⟨own, rfl⟩ := own; exact ⟨⟨rfl, rfl, rfl⟩, fun k => ⟨_, _, ⟨own, rfl⟩, rfl, rfl, hands, bare⟩⟩)
        | (cases own; exact ⟨⟨rfl, rfl, rfl⟩, fun k => ⟨_, _, rfl, rfl, rfl, hands, bare⟩⟩)
    | ip _ _ _ =>
      cases missed
      obtain ⟨received, none_, up, rfl⟩ := own
      exact ⟨⟨rfl, rfl, rfl⟩, fun k => ⟨_, _, ⟨received, none_, up, rfl⟩, rfl, rfl, hands, bare⟩⟩
    | arpBad _ _ _ =>
      cases missed
      obtain ⟨received, recognized, packet, rfl⟩ := own
      exact ⟨⟨rfl, rfl, rfl⟩, fun k => ⟨_, _, ⟨received, recognized, packet, rfl⟩, rfl, rfl, hands, bare⟩⟩
    | arpIgnored _ _ =>
      cases missed
      obtain ⟨received, packet, why, rfl⟩ := own
      exact ⟨⟨rfl, rfl, rfl⟩, fun k => ⟨_, _, ⟨received, packet, why, rfl⟩, rfl, rfl, hands, bare⟩⟩
    | send f w =>
      cases missed
      obtain ⟨sends, rfl⟩ := own
      have fresh (k : Nat) : ({ q.arp with clock := k } : _root_.Link.Station.State).fresh (q.station c).timeout =
          q.arp.fresh (q.station c).timeout := by
        simp [_root_.Link.Station.State.fresh, table]
      exact ⟨⟨rfl, rfl, rfl⟩, fun k => ⟨_, _, ⟨(fresh k).symm ▸ sends, rfl⟩, rfl, rfl, hands, bare⟩⟩
    | reply _ _ => obtain ⟨_, _, held, _⟩ := own; rw [owed] at held; cases held
    | forget _ _ => obtain ⟨held, _⟩ := own; rw [table] at held; cases held
  | arpResolutionFailed _ =>
    obtain ⟨-, -, -, -, -, exhausted, -⟩ := step
    simp [_root_.Link.Calls.State.ArpRetriesExhausted, unanswered] at exhausted
  | retargetNa _ _ =>
    obtain ⟨-, -, _, _, held, -⟩ := step
    rw [nd] at held
    simp [_root_.Link.Calls.State.initial] at held
  | up _ _ =>
    obtain ⟨_, _, held, -⟩ := step
    rw [nd] at held
    simp [_root_.Link.Calls.State.initial] at held
  | collectDest d =>
    cases step
    have same : q.nd.dest.collect d = q.nd.dest := by
      rw [nd]
      funext x
      simp [_root_.Link.Calls.State.initial, _root_.Link.Nd.Host.DestinationCache.collect]
    exact ⟨⟨rfl, rfl, by rw [same]⟩, fun _ => rfl⟩
  | address4 rq =>
    cases rq with
    | install a => cases step; exact ⟨⟨by split <;> rfl, by split <;> rfl, by split <;> rfl⟩, fun k =>
        apply_ite (_root_.Link.Calls.State.at · k) _ _ _⟩
    | withdraw a =>
      cases step
      exact ⟨⟨congrArg (fun replies => { q.arp with owed := replies }) (by rw [owed]; rfl), rfl, rfl⟩, fun _ => rfl⟩
  | sendRefused _ _ _ =>
    obtain ⟨why, same⟩ := step
    refine ⟨by rw [same]; exact ⟨rfl, rfl, rfl⟩, fun k => ⟨?_, by rw [same]⟩⟩
    have cool4 (k : Nat) (hop) : ¬ (q.at k).ArpCoolingDown hop := by
      rintro ⟨_, held, -⟩
      rw [show (q.at k).failed4 = [] from failed4] at held
      cases held
    have cool6 (k : Nat) (hop) : ¬ (q.at k).nd.CoolingDown hop (q.at k).arp.clock := by
      rintro ⟨_, held, -⟩
      rw [show (q.at k).nd = _ from nd] at held
      cases held
    have here4 : ∀ hop, ¬ q.ArpCoolingDown hop := cool4 q.arp.clock
    have here6 : ∀ hop, ¬ q.nd.CoolingDown hop q.arp.clock := cool6 q.arp.clock
    simp only [_root_.Link.Calls.SendRefusable, cool4, cool6, here4, here6, false_or, or_false] at why ⊢
    exact why
  | deviceRefusedOwn _ dropped =>
    cases dropped with
    | keep => cases step; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
    | reply _ _ => obtain ⟨_, _, ⟨_, _, held, _⟩, _⟩ := step; rw [owed] at held; cases held
    | _ => cases untimed
  | ipv6DisabledDrop _ _ =>
    obtain ⟨bare, off, received, data, rfl⟩ := step
    exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨bare, off, received, data, rfl⟩⟩
  | queryReport _ _ | queryParameters _ =>
    obtain ⟨asked, rfl⟩ := step
    exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨asked, rfl⟩⟩
  | deviceRefusedSend _ _ _ => cases step; exact ⟨⟨rfl, rfl, rfl⟩, fun _ => rfl⟩
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨bare, rfl, out⟩ := step
    exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨bare, rfl, out⟩⟩
  | _ => cases untimed

/-- The same of every event with no time that teaches no pair. -/
private theorem untimed_step (unused : Unused c₀ cs) {after : LinkConfigState} (step : LinkConfigStep c₀ cs e after)
    (untimed : (linkConfigRfc c₀).time e = none) (plain : ∀ address mac clock, e ≠ .directLearn4 address mac clock) :
    Unused c₀ after ∧ after.state.arp.clock = cs.state.arp.clock ∧
      ∀ k, LinkConfigStep c₀ (clocked k cs) e (clocked k after) := by
  obtain ⟨table, owed, unanswered, failed4, nd⟩ := unused
  cases e with
  | normal ev =>
    obtain ⟨⟨arp, failed, same⟩, moved⟩ := calls_untimed table owed unanswered failed4 nd step.1 untimed
    exact ⟨⟨by rw [arp, table], by rw [arp, owed], by rw [arp, unanswered], failed.trans failed4, same.trans nd⟩,
      by rw [arp], fun k => ⟨moved k, step.2⟩⟩
  | directAddress4 rq =>
    obtain ⟨⟨arp, failed, same⟩, moved⟩ :=
      calls_untimed (ev := .address4 rq) table owed unanswered failed4 nd step.1 rfl
    exact ⟨⟨by rw [arp, table], by rw [arp, owed], by rw [arp, unanswered], failed.trans failed4, same.trans nd⟩,
      by rw [arp], fun k => ⟨moved k, step.2⟩⟩
  | directSetIpv4Broadcasts bs =>
    cases step
    exact ⟨⟨table, owed, by simp [filterBroadcastArp, unanswered], by simp [filterBroadcastArp, failed4], nd⟩, rfl,
      fun _ => rfl⟩
  | directSetAddress address =>
    cases step
    exact ⟨⟨table, by simp [readdressed, owed], unanswered, failed4, nd⟩, rfl, fun _ => rfl⟩
  | directRequest6 _ _ _ _ => cases untimed
  | directLearn4 address mac clock => exact absurd rfl (plain address mac clock)

private theorem runs_snoc_iff {S E : Type} {init : S → Prop} {step : S → E → S → Prop} {log : List E} {e : E} {s : S} :
    Runs init step (log ++ [e]) s ↔ ∃ before, Runs init step log before ∧ step before e s := by
  constructor
  · intro runs
    generalize eq : log ++ [e] = all at runs
    cases runs with
    | nil _ => simp at eq
    | snoc runs step =>
      obtain ⟨rfl, last⟩ := List.append_inj' eq rfl
      cases last
      exact ⟨_, runs, step⟩
  · rintro ⟨before, runs, step⟩
    exact .snoc runs step

private theorem runs_nil_iff {S E : Type} {init : S → Prop} {step : S → E → S → Prop} {s : S} :
    Runs init step ([] : List E) s ↔ init s := by
  refine ⟨fun runs => ?_, .nil⟩
  generalize eq : ([] : List E) = all at runs
  cases runs with
  | nil start => exact start
  | snoc _ _ => simp at eq

/-- The passing of time, and nothing else. -/
def OnlyTicks (l : List LinkConfigEv) : Prop := ∀ e ∈ l, ∃ t, e = .normal (.tick t)

/-- Nothing is overdue for a link that did nothing yet, whatever the device put off. -/
theorem start_not_overdue (c : _root_.Link.Calls.Config) (deferrals : Nat → Option Bool) (t : Nat) :
    ¬ ({ (_root_.Link.Calls.State.initial c₀).nd with deferrals } : _root_.Link.Calls.NdState).Overdue c t := by
  rintro ⟨-, ⟨a, d, test, -⟩ | ⟨a, en, found, -⟩ | ⟨a, act, owed, -⟩ | ⟨s, owed, -⟩ | ⟨a, d, router, -⟩⟩
  · cases test
  · cases found
  · cases owed
  · cases owed
  · cases router

/-- A tick moves the clock of an unused link and nothing else. -/
private theorem runs_ticks {start : List LinkConfigEv} (ticks : OnlyTicks start)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) start cs) :
    ∃ t, cs = clocked t (linkConfigInit c₀) := by
  induction runs with
  | nil first => exact ⟨0, first⟩
  | @snoc log before after e _ step ih =>
    obtain ⟨t, rfl⟩ := ih fun e there => ticks e (List.mem_append_left _ there)
    obtain ⟨t', rfl⟩ := ticks e (by simp)
    obtain ⟨⟨-, m, missed, state⟩, broadcasts, address⟩ := step
    have : m = false := by
      cases m with
      | false => rfl
      | true => exact ((missed.mp rfl).elim (fun h => by cases h) (start_not_overdue _ _ t')).elim
    subst this
    obtain ⟨_, _, _⟩ := after
    cases state; cases broadcasts; cases address
    exact ⟨t', rfl⟩

/-- The native link starts with a vacuously supported ARP record. -/
theorem LinkArpTableHeld.of_only_ticks {s : LinkLayerState.ArrayLink} {start : List LinkConfigEv}
    (ticks : OnlyTicks start) (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) start cs) :
    LinkArpTableHeld c₀ s start := by
  refine ⟨cs, runs, ?_⟩
  obtain ⟨_, rfl⟩ := runs_ticks ticks runs
  simp [clocked, linkConfigInit, _root_.Link.Calls.State.initial,
    _root_.Link.Calls.State.at]

/-- Ordinary Link events keep the installed Link settings. -/
theorem linkConfigRuns_normal_settings {start : List LinkConfigEv} {events : List _root_.Link.Calls.Ev}
    {previous : LinkConfigState}
    (earlier : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) start previous)
    (later : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ events.map .normal) cs) :
    effectiveConfig c₀ previous = effectiveConfig c₀ cs := by
  induction events using List.reverseRecOn generalizing cs with
  | nil =>
    simp only [List.map_nil, List.append_nil] at later
    obtain ⟨⟨routes, address⟩, _⟩ := linkConfigRuns_agree earlier later
    simp only [effectiveConfig, routes, address]
  | append_singleton earlierEvents ev ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc, runs_snoc_iff] at later
    obtain ⟨middle, followed, step⟩ := later
    rw [ih followed]
    simp only [effectiveConfig, step.2.1, step.2.2]

/-- At the reached clock, the tick and flush suffix keeps the earlier request and failure records. -/
theorem linkConfigRuns_onlyTime_arp {start : List LinkConfigEv} {ticks : List _root_.Link.Calls.Ev}
    {t : Nat} (just : LinkLayerState.OnlyTime t ticks)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ ticks.map .normal) cs) :
    ∃ old, Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) start old ∧
      cs.state.arp.table.Sublist old.state.arp.table ∧ cs.state.arp.asked = old.state.arp.asked ∧
      cs.state.arp.unanswered = old.state.arp.unanswered ∧ cs.state.failed4 = old.state.failed4 := by
  induction ticks using List.reverseRecOn generalizing cs with
  | nil =>
    simp only [List.map_nil, List.append_nil] at runs
    exact ⟨cs, runs, .refl _, rfl, rfl, rfl⟩
  | append_singleton earlier ev ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc, runs_snoc_iff] at runs
    obtain ⟨prior, prefixRun, last⟩ := runs
    obtain ⟨old, oldRun, priorTable, priorAsked, priorPending, priorFailed⟩ :=
      ih (fun e member => just e (List.mem_append_left _ member)) prefixRun
    have finalStep : _root_.Link.Calls.Step (effectiveConfig c₀ prior) prior.state ev cs.state := last.1
    have empty : Runs (· = prior.state) (_root_.Link.Calls.Step (effectiveConfig c₀ prior)) [] prior.state :=
      .nil rfl
    have suffix : Runs (· = prior.state) (_root_.Link.Calls.Step (effectiveConfig c₀ prior)) [ev] cs.state :=
      empty.snoc finalStep
    obtain ⟨table, asked, pending, failed⟩ := LinkLayerState.OnlyTime.arp_record
      (fun e member => just e (List.mem_append_right _ member)) suffix
    exact ⟨old, oldRun, table.trans priorTable, asked.trans priorAsked, pending.trans priorPending,
      failed.trans priorFailed⟩

/-- Advancing the recorded clock without a call leaves each native request timestamp
in the same reached ARP log. -/
theorem LinkArpRequestsRecorded.after_time {s s' : LinkLayerState.ArrayLink}
    {start : List LinkConfigEv} {ticks : List _root_.Link.Calls.Ev} {time : Nat}
    (recorded : LinkArpRequestsRecorded c₀ s start)
    (rows : s'.neighbours.val = s.neighbours.val) (timeOnly : LinkLayerState.OnlyTime time ticks)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ ticks.map .normal) cs) :
    LinkArpRequestsRecorded c₀ s' (start ++ ticks.map .normal) := by
  obtain ⟨before, prior, _, asked, _, _⟩ := linkConfigRuns_onlyTime_arp timeOnly runs
  have requests := (recorded.read prior).same rows
  refine ⟨cs, runs, fun row member at_ when_ => ?_⟩
  rw [asked]
  exact requests row member at_ when_

/-- A suffix consisting of the actual tick and flush events only removes table entries. -/
theorem linkConfigRuns_onlyTime_table {start : List LinkConfigEv} {ticks : List _root_.Link.Calls.Ev}
    {t : Nat} (just : LinkLayerState.OnlyTime t ticks)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ ticks.map .normal) cs) :
    ∃ old, Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) start old ∧
      cs.state.arp.table.Sublist old.state.arp.table := by
  obtain ⟨old, prior, table, _, _, _⟩ := linkConfigRuns_onlyTime_arp just runs
  exact ⟨old, prior, table⟩

/-- The setting event itself leaves the ARP table for the setter's ensuing forget events. -/
theorem linkConfigRuns_broadcasts_table {start : List LinkConfigEv} {broadcasts : List _root_.Link.Bytes}
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ [.directSetIpv4Broadcasts broadcasts]) cs) :
    ∃ old, Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) start old ∧
      cs.state.arp.table = old.state.arp.table := by
  obtain ⟨old, prefixRun, last⟩ := runs_snoc_iff.mp runs
  have result : cs = { old with
      broadcasts := broadcasts
      state := filterBroadcastArp (LinkDriven.withBroadcasts c₀ broadcasts) old.state } := last
  rw [result]
  exact ⟨old, prefixRun, rfl⟩

/-- A directed-broadcast setting does not change the record of requests. -/
theorem linkConfigRuns_broadcasts_requests {start : List LinkConfigEv} {broadcasts : List _root_.Link.Bytes}
    (ran : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ [.directSetIpv4Broadcasts broadcasts]) cs) :
    ∃ prior, Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) start prior ∧
      cs.state.arp.asked = prior.state.arp.asked := by
  obtain ⟨prior, earlier, step⟩ := runs_snoc_iff.mp ran
  have returned : cs = { prior with
      broadcasts := broadcasts
      state := filterBroadcastArp (LinkDriven.withBroadcasts c₀ broadcasts) prior.state } := step
  exact ⟨prior, earlier, by rw [returned]; rfl⟩

private theorem LinkArpTableHeld.after_unchanged_setting {before after : LinkLayerState.ArrayLink}
    {start : List LinkConfigEv} {event : LinkConfigEv} (held : LinkArpTableHeld c₀ before start)
    (rows : after.neighbours = before.neighbours) (clock : after.now = before.now)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ [event]) cs)
    (same : ∀ {prior}, LinkConfigStep c₀ prior event cs → cs.state.arp.table = prior.state.arp.table) :
    LinkArpTableHeld c₀ after (start ++ [event]) := by
  obtain ⟨_, prefixRun, step⟩ := runs_snoc_iff.mp runs
  refine ⟨cs, runs, fun entry member => ?_⟩
  rw [same step] at member
  simpa only [LinkLayerState.ArpEntryHasRow, rows, clock] using held.read prefixRun entry member

private theorem LinkArpRequestsRecorded.after_unchanged_setting {before after : LinkLayerState.ArrayLink}
    {start : List LinkConfigEv} {event : LinkConfigEv} (held : LinkArpRequestsRecorded c₀ before start)
    (rows : after.neighbours = before.neighbours)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ [event]) cs)
    (same : ∀ {prior}, LinkConfigStep c₀ prior event cs → cs.state.arp.asked = prior.state.arp.asked) :
    LinkArpRequestsRecorded c₀ after (start ++ [event]) := by
  obtain ⟨_, prefixRun, step⟩ := runs_snoc_iff.mp runs
  have recorded := (held.read prefixRun).same (congrArg (·.val) rows)
  refine ⟨cs, runs, fun row member stamp asked => ?_⟩
  rw [same step]
  exact recorded row member stamp asked

/-- Installing or withdrawing an IPv4 address keeps the row's recorded request. -/
theorem LinkArpRequestsRecorded.after_address4 {before after : LinkLayerState.ArrayLink}
    {start : List LinkConfigEv} {asked : StackBoundary.Address4Request}
    (held : LinkArpRequestsRecorded c₀ before start) (rows : after.neighbours = before.neighbours)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ [.directAddress4 asked]) cs) :
    LinkArpRequestsRecorded c₀ after (start ++ [.directAddress4 asked]) := by
  refine held.after_unchanged_setting rows runs fun {_} step => ?_
  have actual := step.1
  cases asked with
  | install _ =>
    simp only [_root_.Link.Calls.Step] at actual
    rw [actual]
    split <;> rfl
  | withdraw _ =>
    simp only [_root_.Link.Calls.Step] at actual
    rw [actual]

/-- The IPv6 address setter keeps the IPv4 rows' recorded request times. -/
theorem LinkArpRequestsRecorded.after_request6 {before after : LinkLayerState.ArrayLink}
    {start : List LinkConfigEv} {time : Nat} {asked : StackBoundary.AddressRequest}
    {own : List _root_.Link.Nd.Host.OwnAddress} {reports : List StackBoundary.AddressReport}
    (held : LinkArpRequestsRecorded c₀ before start) (rows : after.neighbours = before.neighbours)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ [.directRequest6 time asked own reports]) cs) :
    LinkArpRequestsRecorded c₀ after (start ++ [.directRequest6 time asked own reports]) := by
  refine held.after_unchanged_setting rows runs fun {_} step => ?_
  obtain ⟨_, _, _, branches⟩ := step.1
  rcases branches with ⟨_, _, _, returned⟩ | ⟨_, _, _, _, _, returned⟩ <;> rw [returned] <;> rfl

/-- The IPv4 address setter keeps the already recorded neighbour pairs. -/
theorem LinkArpTableHeld.after_address4 {before after : LinkLayerState.ArrayLink}
    {start : List LinkConfigEv} {asked : StackBoundary.Address4Request}
    (held : LinkArpTableHeld c₀ before start) (rows : after.neighbours = before.neighbours)
    (clock : after.now = before.now)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ [.directAddress4 asked]) cs) :
    LinkArpTableHeld c₀ after (start ++ [.directAddress4 asked]) := by
  refine held.after_unchanged_setting rows clock runs fun {_} step => ?_
  have actual := step.1
  cases asked with
  | install _ =>
    simp only [_root_.Link.Calls.Step] at actual
    rw [actual]
    split <;> rfl
  | withdraw _ =>
    simp only [_root_.Link.Calls.Step] at actual
    rw [actual]

/-- The IPv6 address setter keeps the already recorded IPv4 neighbour pairs. -/
theorem LinkArpTableHeld.after_request6 {before after : LinkLayerState.ArrayLink}
    {start : List LinkConfigEv} {time : Nat} {asked : StackBoundary.AddressRequest}
    {own : List _root_.Link.Nd.Host.OwnAddress} {reports : List StackBoundary.AddressReport}
    (held : LinkArpTableHeld c₀ before start) (rows : after.neighbours = before.neighbours)
    (clock : after.now = before.now)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ [.directRequest6 time asked own reports]) cs) :
    LinkArpTableHeld c₀ after (start ++ [.directRequest6 time asked own reports]) := by
  refine held.after_unchanged_setting rows clock runs fun {_} step => ?_
  obtain ⟨_, _, _, branches⟩ := step.1
  rcases branches with ⟨_, _, _, returned⟩ | ⟨_, _, _, _, _, returned⟩ <;> rw [returned] <;> rfl

/-- The exact teaching event leaves the prior list of ARP request times intact. -/
theorem linkConfigRuns_taught_requests {start : List LinkConfigEv}
    {address : Aeneas.Std.U32} {mac : Aeneas.Std.Array Aeneas.Std.U8 6#usize} {t : Aeneas.Std.U64}
    (ran : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀)
      (start ++ [.directLearn4 address mac t]) cs) :
    ∃ prior, Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) start prior ∧
      cs.state.arp.asked = prior.state.arp.asked := by
  obtain ⟨prior, earlier, _, returned⟩ := runs_snoc_iff.mp ran
  exact ⟨prior, earlier, by rw [returned]; rfl⟩

/-- A teaching updates the chosen sender's pair and leaves the other recorded entries in place. -/
theorem linkConfigRuns_taught_table {start : List LinkConfigEv}
    {address : Aeneas.Std.U32} {mac : Aeneas.Std.Array Aeneas.Std.U8 6#usize} {t : Aeneas.Std.U64}
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ [.directLearn4 address mac t]) cs) :
    ∃ old, Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) start old ∧
      cs.state.arp.table = taughtTable old.state.arp.table address mac t := by
  obtain ⟨old, prefixRun, _, result⟩ := runs_snoc_iff.mp runs
  rw [result]
  exact ⟨old, prefixRun, rfl⟩

/-- Moving the recorded clock to the actual reached time preserves the live-row converse. -/
theorem LinkArpTableHeld.after_time
    {before after : LinkLayerState.ArrayLink} {start : List LinkConfigEv}
    {ticks : List _root_.Link.Calls.Ev} {old : LinkConfigState}
    (held : LinkArpTableHeld c₀ before start)
    (priorRun : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) start old)
    (prior : LinkLayerState.StateInv (effectiveConfig c₀ old) before old.state)
    (just : LinkLayerState.OnlyTime after.now.val ticks)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ ticks.map .normal) cs)
    (returned : LinkLayerState.StateInv (effectiveConfig c₀ cs) after cs.state)
    (sameRows : after.neighbours = before.neighbours) (sameKeep : after.keep_ms = before.keep_ms)
    (fresh : ∀ entry ∈ cs.state.arp.table, cs.state.arp.clock < entry.2 + (effectiveConfig c₀ cs).station.timeout)
    (withinClock : after.now.val < Aeneas.Std.U64.max) :
    LinkArpTableHeld c₀ after (start ++ ticks.map .normal) := by
  obtain ⟨other, observed, subset⟩ := linkConfigRuns_onlyTime_table just runs
  rw [(linkConfigRuns_agree observed priorRun).2.arp_eq] at subset
  exact ⟨cs, runs, prior.arp_table_held_of_fresh_sublist
    (held.read priorRun) returned sameRows sameKeep subset fresh withinClock⟩

/-- As time passes for a link that did nothing yet, it logs ticks alone: it has no entry to flush. -/
theorem onlyTicks_of_start {es : List _root_.Link.Calls.Ev} (just : LinkLayerState.OnlyTime t es)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (es.map .normal) cs) : OnlyTicks (es.map .normal) := by
  have either : ∀ e ∈ es.map LinkConfigEv.normal, e = .normal (.tick t) ∨
      ∃ entry after, e = .normal (.station (.flush t entry after)) := by
    intro e there
    obtain ⟨ev, member, rfl⟩ := List.mem_map.mp there
    rcases just ev member with rfl | ⟨entry, after, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨entry, after, rfl⟩
  clear just
  generalize es.map LinkConfigEv.normal = all at runs either ⊢
  induction runs with
  | nil _ => exact fun e there => nomatch there
  | @snoc log before after e ran step ih =>
    have ticks := ih fun e there => either e (List.mem_append_left _ there)
    obtain ⟨k, rfl⟩ := runs_ticks ticks ran
    intro e' there
    rcases List.mem_append.mp there with there | there
    · exact ticks e' there
    · obtain rfl := List.mem_singleton.mp there
      rcases either e' (by simp) with rfl | ⟨entry, learned, rfl⟩
      · exact ⟨t, rfl⟩
      · obtain ⟨⟨_, _, ⟨-, held, -⟩, -⟩, -⟩ := step
        cases held

/-- The history before the first event with a time, without the ticks it starts with. -/
private theorem runs_untimed {start : List LinkConfigEv} (ticks : OnlyTicks start)
    (untimed : ∀ e ∈ pre, (linkConfigRfc c₀).time e = none)
    (plain : ∀ address mac clock, .directLearn4 address mac clock ∉ pre)
    (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ pre) cs) :
    ∃ cs₀ t, Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) pre cs₀ ∧ Unused c₀ cs₀ ∧ cs = clocked t cs₀ := by
  induction pre using List.reverseRecOn generalizing cs with
  | nil =>
    rw [List.append_nil] at runs
    obtain ⟨t, rfl⟩ := runs_ticks ticks runs
    exact ⟨_, t, .nil rfl, .init, rfl⟩
  | append_singleton pre e ih =>
    rw [← List.append_assoc, runs_snoc_iff] at runs
    obtain ⟨before, runs, step⟩ := runs
    obtain ⟨cs₀, t, ran, unused, rfl⟩ := ih (fun e there => untimed e (List.mem_append_left _ there))
      (fun a m k there => plain a m k (List.mem_append_left _ there)) runs
    obtain ⟨after, clock, moved⟩ := untimed_step (unused.clocked t) step (untimed e (by simp))
      (fun a m k is => plain a m k (by simp [is]))
    refine ⟨clocked cs₀.state.arp.clock cs, t, .snoc ran (moved cs₀.state.arp.clock), after.clocked _, ?_⟩
    change cs = clocked t cs
    have : cs.state.arp.clock = t := clock
    rw [← this]; rfl

/-- **The ticks a link starts with can be left out.** The history without them is allowed, and either it ends in
the same state, or no event had a time: there is nothing to finish, with the ticks or without, no answer is owed,
Neighbor Discovery stands as at the start, and the two states differ in their clock alone. -/
theorem ticks_left_out {start : List LinkConfigEv} (ticks : OnlyTicks start)
    (late : TaughtLate c₀ l) (runs : Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (start ++ l) cs) :
    ∃ cs', Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs' ∧
      (cs' = cs ∨ (∀ t, Finishes c₀ cs' t) ∧ (linkConfigRfc c₀).Finished (start ++ l) ∧
        cs'.state.arp.owed = [] ∧ cs'.state.nd = (_root_.Link.Calls.State.initial c₀).nd ∧
        ∃ t, cs = { cs' with state := cs'.state.at t }) := by
  have split : (∀ e ∈ l, (linkConfigRfc c₀).time e = none) ∨ ∃ pre e post t, l = pre ++ e :: post ∧
      (∀ e ∈ pre, (linkConfigRfc c₀).time e = none) ∧ (linkConfigRfc c₀).time e = some t := by
    clear runs late
    induction l with
    | nil => exact .inl fun e there => by cases there
    | cons first rest ih =>
      cases timed : (linkConfigRfc c₀).time first with
      | some t => exact .inr ⟨[], first, rest, t, rfl, by simp, timed⟩
      | none =>
        rcases ih with all | ⟨pre, e, post, t, rfl, all, at_⟩
        · exact .inl (List.forall_mem_cons.mpr ⟨timed, all⟩)
        · exact .inr ⟨first :: pre, e, post, t, rfl, List.forall_mem_cons.mpr ⟨timed, all⟩, at_⟩
  have plain {pre post : List LinkConfigEv} (is : l = pre ++ post) (all : ∀ e ∈ pre, (linkConfigRfc c₀).time e = none) :
      ∀ address mac clock, .directLearn4 address mac clock ∉ pre := by
    intro address mac clock there
    obtain ⟨before, after, rfl⟩ := List.append_of_mem there
    obtain ⟨e, member, timed⟩ := late before address mac clock (after ++ post) (by rw [is]; simp)
    exact timed (all e (List.mem_append_left _ member))
  rcases split with all | ⟨pre, e, post, t, rfl, all, timed⟩
  · obtain ⟨cs₀, t, ran, unused, rfl⟩ := runs_untimed ticks all (plain (List.append_nil l).symm all) runs
    exact ⟨cs₀, ran, .inr ⟨unused.finishes, ⟨_, runs, (unused.clocked t).done⟩, unused.owed, unused.nd, t, rfl⟩⟩
  · refine ⟨cs, ?_, .inl rfl⟩
    have none_ := plain rfl all
    clear late plain
    induction post using List.reverseRecOn generalizing cs with
    | nil =>
      rw [← List.append_assoc, runs_snoc_iff] at runs
      obtain ⟨before, runs, step⟩ := runs
      obtain ⟨cs₀, t', ran, -, rfl⟩ := runs_untimed ticks all none_ runs
      have zero : cs₀.state.arp.clock = 0 := by
        rw [linkConfigRuns_clock_eq_latest ran]
        clear ran runs none_
        induction pre with
        | nil => rfl
        | cons first rest ih =>
          rw [latest, all first List.mem_cons_self, ih fun e there => all e (List.mem_cons_of_mem _ there)]
          rfl
      have back := configStep_at step timed (Nat.zero_le t)
      have same : clocked 0 (clocked t' cs₀) = cs₀ := by rw [← zero]; rfl
      exact .snoc ran (same ▸ back)
    | append_singleton post last ih =>
      have cut : pre ++ e :: (post ++ [last]) = (pre ++ e :: post) ++ [last] := by simp
      rw [cut, ← List.append_assoc, runs_snoc_iff] at runs
      obtain ⟨before, runs, step⟩ := runs
      rw [cut]
      exact .snoc (ih runs) step

/-- A pair taught to a link made at `t₀` is entered at `t₀`. Without the tick there is no such event. -/
theorem taught_needs_tick (address : Aeneas.Std.U32) (mac : Aeneas.Std.Array Aeneas.Std.U8 6#usize) (clock : Aeneas.Std.U64)
    (late : 0 < clock.val) (cs : LinkConfigState) :
    ¬ Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) [.directLearn4 address mac clock] cs := by
  rw [← List.nil_append [_], runs_snoc_iff]
  rintro ⟨before, runs, same, -⟩
  rw [runs_nil_iff] at runs
  subst runs
  exact absurd same (Nat.ne_of_gt late)

#print axioms ticks_left_out
#print axioms onlyTicks_of_start

end LinkLayerForm
