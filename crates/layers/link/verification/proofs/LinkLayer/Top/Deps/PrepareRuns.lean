import LinkLayer.Lemmas.AskTotal
import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Lemmas.WakeProgress.SettlePost
import LinkLayer.Top.Deps.TopDeps

/-! # What `prepare` does is silent

`prepare` runs the link's timers, drops what is owed too late, and fails the resolutions whose requests are spent. From the
start of the call that is a run of silent events of the reading at the call's time (`prepare_runs`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect LinkLayerNdBridge

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s t u : lm.State}
  {q r : _root_.Link.Calls.State}

/-- From `s` and the reading's state `q`, silent events at the link's clock lead to `t` and `r`. -/
structure Quietly (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (t : lm.State)
    (es : List _root_.Link.Calls.Ev) (r : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es r
  silent : ∀ e ∈ es, LinkSilentAt c s.now.val e
  clock : t.now = s.now
  inv : StateInv c t r
  solicit_at : SolicitAtInv s → SolicitAtInv t
  clean : CleanAt c s q s.now.val → CleanAt c t r s.now.val

theorem Quietly.rfl (inv : StateInv c s q) : Quietly c s q s [] q :=
  ⟨.nil _root_.rfl, fun _ none_ => absurd none_ List.not_mem_nil, _root_.rfl, inv, id, id⟩

theorem Quietly.trans {es fs : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State} (first : Quietly c s q t es r)
    (next : Quietly c t r u fs q') : Quietly c s q u (es ++ fs) q' where
  runs := runs_append first.runs next.runs
  silent e there := (List.mem_append.mp there).elim (first.silent e) fun there => first.clock ▸ next.silent e there
  clock := next.clock.trans first.clock
  inv := next.inv
  solicit_at := next.solicit_at ∘ first.solicit_at
  clean clean := by
    have := next.clean
    rw [first.clock] at this
    exact this (first.clean clean)

private theorem silent_of_nil {es : List _root_.Link.Calls.Ev} {n : Nat} (below : es.flatMap (_root_.Link.Calls.rfc c).below = [])
    (above : es.flatMap (_root_.Link.Calls.rfc c).above = []) (up : es.flatMap (_root_.Link.Calls.rfc c).up = [])
    (down : es.flatMap (_root_.Link.Calls.rfc c).down = [])
    (times : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some n) :
    ∀ e ∈ es, LinkSilentAt c n e := fun e there =>
  ⟨List.flatMap_eq_nil_iff.mp below e there, List.flatMap_eq_nil_iff.mp above e there, List.flatMap_eq_nil_iff.mp up e there,
    List.flatMap_eq_nil_iff.mp down e there, times e there⟩

private theorem timers_run (deps : TopDeps (lm := lm) c) (inv : StateInv c s q) :
    ∃ t es r, PrepareTimers lm.mem s t ∧ Quietly c s q t es r := by
  by_cases due : s.now ≥ s.due
  · obtain ⟨t, es, r, run, runs, below, above, up, down, times, inv', clean, clock, -⟩ := deps.timers_spec inv due
    exact ⟨t, es, r, .due due run, runs, silent_of_nil below above up down times, clock, inv',
      (timers_now_solicit run).2, clean⟩
  · exact ⟨s, [], q, .early due, .rfl inv⟩

private theorem prune_runs (deps : TopDeps (lm := lm) c) (inv : StateInv c s q) :
    ∃ t es r, PreparePrune lm.mem s s.now t ∧ Quietly c s q t es r := by
  by_cases owes : s.owed_len > 0#usize
  · obtain ⟨t, es, r, run, runs, below, above, up, down, times, inv', clean, clock, -⟩ := deps.prune_owed_spec inv
    exact ⟨t, es, r, .owed owes run, runs, silent_of_nil below above up down times, clock, inv',
      (prune_owed_now_solicit run).2, clean⟩
  · exact ⟨s, [], q, .empty owes, .rfl inv⟩

private theorem due_quietly (inv : StateInv c s q) {due : U64} (next : discovery.Link.next_due lm.mem s = ok due) :
    Quietly c s q { s with due } [] q := by
  obtain ⟨_, run, bound, -⟩ := LinkLayerNdCore.next_due_spec s inv.own_len_le
  obtain rfl := Library.ok_inj (run.symm.trans next)
  exact { Quietly.rfl inv with inv := inv.with_due bound }

private theorem arp_runs (inv : StateInv c s q) {header} (tail : PrepareArp lm.mem s.now s header t) :
    ∃ es r, Quietly c s q t es r ∧ (Settled s → Settled t) := by
  cases tail with
  | quiet => exact ⟨[], q, .rfl inv, id⟩
  | request _ run =>
    obtain ⟨_, _, es, r, went⟩ := request_header_spec_with_nd inv
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (went.run.symm.trans run)
    have clock : _ = s.now := congrArg (·.now) went.frame
    refine ⟨es, r, ⟨went.runs, went.silent, clock, went.inv, fun timed => ?_, fun clean => ?_⟩, fun settled => ?_⟩
    · rw [went.frame]; exact timed
    · have nd := went.nd_stable clean.1 clean.settled.2.1
      exact cleanAt_of_not_overdue went.inv (le_of_eq (congrArg UScalar.val clock)) (by rw [nd]; exact clean.1)
        (by rw [nd]; exact clean.2.1)
    · exact settled.of_nd (congrArg (·.nd) went.frame) clock (request_header_upward_length_le inv run)
        (tablePlaces_eq.mp (request_header_places run)).2.2

theorem ask_runs (inv : StateInv c s q) {header} (ask : PrepareAsk lm.mem s header t) :
    ∃ es r, Quietly c s q t es r ∧ (Settled s → Settled t) := by
  cases ask with
  | nd => exact ⟨[], q, .rfl inv, id⟩
  | due _ _ _ next tail =>
    have stored := due_quietly inv next
    obtain ⟨es, r, went, settled⟩ := arp_runs stored.inv tail
    exact ⟨_, r, stored.trans went, fun before => settled (before.of_nd rfl rfl le_rfl)⟩
  | idle _ tail => exact arp_runs inv tail

/-- After its prefix `prepare` does what is silent. -/
theorem settled_runs {now : U64} {s1 s2 : lm.State} (settle : PrepareSettle lm.mem u now s1 s2 s) (inv : StateInv c s q) :
    ∃ offered t es r, lm.layer.prepare u now = ok (offered, t) ∧ Quietly c s q t es r ∧ (Settled s → Settled t) := by
  by_cases held : deferredAt s.deferred s.now = true
  · obtain ⟨t, is⟩ := held_total inv
    refine ⟨none, t, [], q, (prepare_effect lm.mem ..).mpr (.held settle held is), ?_, fun settled => ?_⟩
    · cases is with
      | nd | idle => exact .rfl inv
      | due _ _ _ next => exact due_quietly inv next
    · exact settled.of_nd (congrArg (·.nd) is.with_due) (congrArg (·.now) is.with_due)
        (le_of_eq (congrArg (·.owed_up_len.val) is.with_due).symm) (congrArg (·.owed_up.val.length) is.with_due)
  · have free : deferredAt s.deferred s.now = false := by simpa using held
    obtain ⟨header, t, ask⟩ := ask_total inv
    obtain ⟨es, r, went, settles⟩ := ask_runs inv ask
    suffices run : ∃ offered, PrepareRun lm.mem u now offered t from
      run.imp fun _ run => ⟨t, es, r, (prepare_effect lm.mem ..).mpr run, went, settles⟩
    cases header with
    | some => exact ⟨_, .asks settle free ask⟩
    | none =>
      by_cases owes : s.owed_len = 0#usize
      · exact ⟨_, .rest settle free ask ((congrArg (·.owed_len) ask.frame).trans owes)⟩
      · obtain ⟨_, run⟩ := owed_goes settle free ask owes inv.owed_start_lt
        exact ⟨_, run⟩

/-- `prepare` keeps the invariant, at the later of the two clocks. -/
theorem prepare_ran {now : U64} {offered} (inv : StateInv c s q) (run : lm.layer.prepare s now = ok (offered, t)) :
    t.now = advancedNow s.now now ∧ ∃ r, StateInv c t r := by
  obtain ⟨_, _, _, settle⟩ := ((prepare_effect lm.mem _ _ _ _).mp run).settles
  obtain ⟨_, post⟩ := LinkLayerWakeProgress.settle_post inv settle
  obtain ⟨_, _, _, r, again, went, -⟩ := settled_runs settle post.inv
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (again.symm.trans run)
  obtain rfl := Library.ok_inj ((advance_eq lm.mem s now).symm.trans settle.advance)
  exact ⟨went.clock.trans post.now_eq, r, went.inv⟩

/-- **What `prepare` does is silent**, from the reading's state `q1` at the start of the call. -/
theorem prepare_runs (deps : TopDeps (lm := lm) c) {now : U64} {q1 : _root_.Link.Calls.State} (inv : StateInv c s q)
    (start : StateInv c (advancedLink s now) q1) :
    ∃ offered s' es q', lm.layer.prepare s now = ok (offered, s') ∧ Quietly c (advancedLink s now) q1 s' es q' ∧ Settled s' := by
  obtain ⟨s2, _, _, timers, first⟩ := timers_run deps start
  obtain ⟨s3, _, _, prune, next⟩ := prune_runs deps first.inv
  have settle : PrepareSettle lm.mem s now (advancedLink s now) s2 s3 :=
    ⟨advance_eq lm.mem s now, timers, first.clock ▸ prune⟩
  obtain ⟨offered, t, _, _, run, rest, settles⟩ := settled_runs settle next.inv
  exact ⟨offered, t, _, _, run, (first.trans next).trans rest, settles (deps.prepare_settled inv settle)⟩

end LinkLayerTop
