import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Top.Form.Runs

/-! # The clock a link starts at

A link made at `t₀` milliseconds begins its history with `.tick t₀`. That event can be left out once an event
at `t₀` or later follows, with settings alone in between: the history without it reaches the same states
(`runs_start_tick`), so it is finished, and can be finished in time, exactly when the other is.

A pair the caller teaches is no setting of that kind (`Settles`). It is entered at the clock of the link, so
before the first timed event the history without the tick would enter it at zero (`taught_needs_tick`). -/

open Machines.Rfc

set_option autoImplicit false

namespace LinkLayerForm

variable {c₀ : _root_.Link.Calls.Config} {pre l : List LinkConfigEv} {e : LinkConfigEv} {cs : LinkConfigState}
  {t t₀ : Nat}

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

/-- A setting that reads no clock: an IPv4 address, the broadcasts, or the hardware address. -/
def Settles : LinkConfigEv → Prop
  | .directAddress4 _ | .directSetIpv4Broadcasts _ | .directSetAddress _ => True
  | _ => False

/-- A setting has one outcome, which leaves the clock and moves with it. -/
private theorem settles_step (settles : Settles e) (before : LinkConfigState) :
    ∃ after, (∀ cs, LinkConfigStep c₀ before e cs ↔ cs = after) ∧
      after.state.arp.clock = before.state.arp.clock ∧
      ∀ k cs, LinkConfigStep c₀ (clocked k before) e cs ↔ cs = clocked k after := by
  cases e with
  | directAddress4 rq =>
    have whole {q : _root_.Link.Calls.State} {cs : LinkConfigState} :
        (cs.state = q ∧ cs.broadcasts = before.broadcasts ∧ cs.address = before.address) ↔
          cs = { before with state := q } := by
      obtain ⟨_, _, _⟩ := cs
      simp only [LinkConfigState.mk.injEq]
      tauto
    cases rq with
    | install a =>
      refine ⟨_, fun cs => whole, ?_, fun k cs => whole.trans ?_⟩
      · dsimp only; split <;> rfl
      · unfold clocked
        dsimp only
        rw [apply_ite (_root_.Link.Calls.State.at · k)]
        exact Iff.rfl
    | withdraw a => exact ⟨_, fun cs => whole, rfl, fun k cs => whole⟩
  | directSetIpv4Broadcasts bs => exact ⟨_, fun _ => Iff.rfl, rfl, fun _ _ => Iff.rfl⟩
  | directSetAddress address => exact ⟨_, fun _ => Iff.rfl, rfl, fun _ _ => Iff.rfl⟩
  | _ => cases settles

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

/-- Before the first timed event the tick has moved the clock and nothing else. -/
private theorem runs_settings (settles : ∀ e ∈ pre, Settles e) :
    ∃ cs₀, cs₀.state.arp.clock = 0 ∧ (∀ cs, Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) pre cs ↔ cs = cs₀) ∧
      ∀ cs, Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (.normal (.tick t₀) :: pre) cs ↔ cs = clocked t₀ cs₀ := by
  induction pre using List.reverseRecOn with
  | nil =>
    refine ⟨linkConfigInit c₀, rfl, fun cs => runs_nil_iff, fun cs => ?_⟩
    have alone := runs_snoc_iff (init := (· = linkConfigInit c₀)) (step := LinkConfigStep c₀) (log := [])
      (e := .normal (.tick t₀)) (s := cs)
    simp only [List.nil_append, runs_nil_iff, exists_eq_left] at alone
    rw [alone]
    have early : ¬ (_root_.Link.Calls.State.initial c₀).nd.Overdue (effectiveConfig c₀ (linkConfigInit c₀)) t₀ := by
      rintro ⟨-, ⟨a, d, test, -⟩ | ⟨a, en, found, -⟩ | ⟨a, act, owed, -⟩ | ⟨s, owed, -⟩ | ⟨a, d, router, -⟩⟩
      · cases test
      · cases found
      · cases owed
      · cases owed
      · cases router
    constructor
    · rintro ⟨⟨-, m, missed, state⟩, broadcasts, address⟩
      have : m = false := by
        cases m with
        | false => rfl
        | true => exact ((missed.mp rfl).elim (fun h => by cases h) early).elim
      subst this
      obtain ⟨_, _, _⟩ := cs
      cases state; cases broadcasts; cases address; rfl
    · rintro rfl
      exact ⟨⟨Nat.zero_le _, false, ⟨fun h => (by cases h), fun h => (h.elim (fun h => by cases h) early).elim⟩, rfl⟩,
        rfl, rfl⟩
  | append_singleton pre e ih =>
    obtain ⟨cs₀, clock, without, with_⟩ := ih fun e member => settles e (List.mem_append_left _ member)
    obtain ⟨after, step, same, moved⟩ := settles_step (c₀ := c₀) (settles e (by simp)) cs₀
    refine ⟨after, same.trans clock, fun cs => ?_, fun cs => ?_⟩
    · rw [runs_snoc_iff]
      simp only [without, exists_eq_left, step]
    · rw [← List.cons_append, runs_snoc_iff]
      simp only [with_, exists_eq_left, moved]

/-- The link's first tick can be left out before an event at its time or later. -/
theorem runs_start_tick (settles : ∀ e ∈ pre, Settles e) (timed : (linkConfigRfc c₀).time e = some t) (le : t₀ ≤ t)
    (cs : LinkConfigState) :
    Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (.normal (.tick t₀) :: (pre ++ e :: l)) cs ↔
      Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (pre ++ e :: l) cs := by
  induction l using List.reverseRecOn generalizing cs with
  | nil =>
    obtain ⟨cs₀, clock, without, with_⟩ := runs_settings (c₀ := c₀) (t₀ := t₀) settles
    rw [← List.cons_append, runs_snoc_iff, runs_snoc_iff]
    simp only [without, with_, exists_eq_left]
    refine ⟨fun step => ?_, fun step => configStep_at step timed le⟩
    have back := configStep_at step timed (Nat.zero_le t)
    have same : clocked 0 (clocked t₀ cs₀) = cs₀ := by
      rw [← clock]; rfl
    rwa [same] at back
  | append_singleton l last ih =>
    have cut : pre ++ e :: (l ++ [last]) = (pre ++ e :: l) ++ [last] := by simp
    rw [cut, ← List.cons_append, runs_snoc_iff, runs_snoc_iff]
    exact exists_congr fun before => and_congr_left fun _ => ih before

/-- It is finished exactly when the other is. -/
theorem finished_start_tick (settles : ∀ e ∈ pre, Settles e) (timed : (linkConfigRfc c₀).time e = some t) (le : t₀ ≤ t) :
    (linkConfigRfc c₀).Finished (.normal (.tick t₀) :: (pre ++ e :: l)) ↔ (linkConfigRfc c₀).Finished (pre ++ e :: l) :=
  exists_congr fun cs => and_congr_left fun _ => runs_start_tick settles timed le cs

/-- It can be finished from a time on exactly when the other can, so both have the same deadlines. -/
theorem recoverable_start_tick (settles : ∀ e ∈ pre, Settles e) (timed : (linkConfigRfc c₀).time e = some t)
    (le : t₀ ≤ t) (from_ : Nat) :
    (linkConfigRfc c₀).Recoverable (.normal (.tick t₀) :: (pre ++ e :: l)) from_ ↔
      (linkConfigRfc c₀).Recoverable (pre ++ e :: l) from_ := by
  refine exists_congr fun more => and_congr_right fun _ => and_congr_right fun _ => ?_
  have := finished_start_tick (l := l ++ more) settles timed le
  simpa only [List.cons_append, List.append_assoc] using this

/-- And it ends at the same time. -/
theorem latest_start_tick (timed : (linkConfigRfc c₀).time e = some t) (le : t₀ ≤ t) :
    (linkConfigRfc c₀).latest (.normal (.tick t₀) :: (pre ++ e :: l)) = (linkConfigRfc c₀).latest (pre ++ e :: l) := by
  have tick : (linkConfigRfc c₀).time (.normal (.tick t₀)) = some t₀ := rfl
  have at_ : t ≤ (linkConfigRfc c₀).latest (pre ++ e :: l) := by
    rw [Machines.Calls.latest_append]
    simp only [latest, timed, Option.getD_some]
    omega
  simp only [latest, tick, Option.getD_some]
  omega

/-- A pair taught to a link made at `t₀` is entered at `t₀`. Without the tick there is no such event. -/
theorem taught_needs_tick (address : Aeneas.Std.U32) (mac : Aeneas.Std.Array Aeneas.Std.U8 6#usize) (clock : Aeneas.Std.U64)
    (late : 0 < clock.val) (cs : LinkConfigState) :
    ¬ Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) [.directLearn4 address mac clock] cs := by
  rw [← List.nil_append [_], runs_snoc_iff]
  rintro ⟨before, runs, same, -⟩
  rw [runs_nil_iff] at runs
  subst runs
  exact absurd same (Nat.ne_of_gt late)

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

end LinkLayerForm
