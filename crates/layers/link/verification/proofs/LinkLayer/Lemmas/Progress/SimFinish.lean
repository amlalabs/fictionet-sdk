import LinkLayer.Lemmas.Progress.PutOff
import LinkLayer.Lemmas.Progress.SimFires

/-! # Every settled state of the record can be finished

This file: `SimFinishPost`, `sim_finish`. -/

open LinkLayerState
open _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

variable {c : _root_.Link.Calls.Config} {dom rdom : List Ip6} {q q' fin : _root_.Link.Calls.State} {t : Nat}
  {es ext : List _root_.Link.Calls.Ev}

/-- The link's own events `ext` from `cur_t` on finish `q`, in `q_fin`. -/
structure SimFinishPost (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) (cur_t : Nat) (ext : List _root_.Link.Calls.Ev) (q_fin : _root_.Link.Calls.State) : Prop where
  own : (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e)
  from_at : (_root_.Link.Calls.rfc c).From cur_t ext
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ext q_fin
  done : _root_.Link.Calls.Done c q_fin

theorem SimProgress.finish (step : SimProgress c dom rdom q t es q') (post : SimFinishPost c q' t ext fin) :
    SimFinishPost c q t (es ++ ext) fin where
  own := own_append step.own post.own
  from_at := from_append step.from_at post.from_at
  runs := runs_append step.runs post.runs
  done := post.done

/-- Time goes on to `t` before anything is overdue, and the timers of what waits for an address test go with it. -/
theorem SimFinishPost.started {now : Nat} (behind : q.arp.clock ≤ t) (later : now ≤ t)
    (on : q.nd.ipv6Disabled = false) (missed : q.nd.missedDeadline = false) (settled : ¬ q.nd.Overdue c t)
    (post : SimFinishPost c (started q t false) t ext fin) : SimFinishPost c q now (startEvents q.nd t ++ ext) fin where
  own := own_append (fun e member => by
    rcases mem_startEvents member with rfl | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩) post.own
  from_at := from_mono later (from_append (fun e member t' time => by
    rcases mem_startEvents member with rfl | ⟨_, _, rfl⟩ <;> exact (Option.some.inj time).le) post.from_at)
  runs := runs_append (runs_started behind on (by simp [_root_.Link.Calls.missedAt, missed, settled])) post.runs
  done := post.done

/-- The simulation goes on at any later time at which nothing is overdue. -/
theorem SimInv.started {next : Nat} (si : SimInv c dom rdom q t) (later : t ≤ next) (settled : ¬ q.nd.Overdue c next) :
    SimInv c dom rdom (started q next false) next :=
  { si with
    clock_le := le_rfl, missed_false := rfl, not_overdue := not_late_started settled
    owedNa_inv := fun s member => (si.owedNa_inv s member).imp_left (Nat.le_trans · later)
    unsendable := fun a en hca hr hnm hnu => by
      have hnone : ∀ act, (a, act) ∉ q.nd.owedNs := fun act hm => by
        rcases (si.owedNs_inv a act hm).2.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hnm hm
        · exact hnu hm
      have hsi : (_root_.LinkLayerProgress.started q next false).nd.since a = q.nd.since a := by
        simp only [_root_.LinkLayerProgress.started, putOff, waiting]
        split
        · split
          · rename_i hm; obtain ⟨⟨_, act⟩, hmem, rfl⟩ := List.mem_map.mp hm; exact absurd hmem (hnone act)
          · rfl
        · simp
      rw [hsi]
      exact si.unsendable a en hca hr hnm hnu }

/-- Putting off what waits for an address test leaves every running timer where it was. -/
theorem simDeadlines_started {next : Nat} (si : SimInv c dom rdom q t) :
    simDeadlines dom (started q next false).nd = simDeadlines dom q.nd := by
  by_cases waits : q.nd.AwaitsTest
  · have since {a} (none_ : ∀ act, (a, act) ∉ q.nd.owedNs) : (started q next false).nd.since a = q.nd.since a := by
      simp [started, putOff, waiting, waits, none_]
    have still : (started q next false).nd.AwaitsTest := waits
    unfold simDeadlines
    rw [ite_eq_left waits, ite_eq_left still]
    refine congrArg (_ ++ · ++ q.nd.owedNs.map fun p => nsUnsendableDue q.nd p.1) (List.filterMap_congr fun a _ => ?_)
    change (q.nd.cache a).bind _ = (q.nd.cache a).bind _
    cases found : q.nd.cache a with
    | none => rfl
    | some en =>
      have kind {act} (owed : (a, act) ∈ q.nd.owedNs) := (si.owedNs_inv a act owed).2.2
      simp only [found, Option.some.injEq, exists_eq_left'] at kind
      dsimp only [Option.bind_some]
      cases reach : en.reach <;> simp only [reach, reduceCtorEq, and_false, and_true, or_false, false_or] at kind ⊢
      case delay => rw [since fun act owed => kind owed]
      all_goals
        change (if (a, _) ∉ q.nd.owedNs ∧ (a, _) ∉ q.nd.owedNs then _ else _) = _
        split
        · rename_i quiet
          rw [since fun act owed => by obtain rfl := kind owed; first | exact quiet.1 owed | exact quiet.2 owed]
          rfl
        · rfl
  · have same : (started q next false).nd.since = q.nd.since := by simp [started, putOff, waiting, waits]
    unfold simDeadlines nsDue nsUnsendableDue
    rw [same]
    rfl

/-- With no timer left the link rests once its clock is told. -/
theorem sim_finish_no_timer (si : SimInv c dom rdom q t) (told : q.nd.owedUp = []) (answered : q.nd.owedNa = [])
    (none_ : simDeadlines dom q.nd ++ rdom.filterMap q.nd.routers = []) : ∃ ext fin, SimFinishPost c q t ext fin := by
  have no {z} : z ∉ simDeadlines dom q.nd ++ rdom.filterMap q.nd.routers := by rw [none_]; exact List.not_mem_nil
  have timer {z} (there : z ∈ simDeadlines dom q.nd) : False := no (List.mem_append_left _ there)
  have tests : ∀ o ∈ q.nd.own, ∀ d, o.status ≠ .tentative d := fun o held d tests => timer (test_deadline held tests)
  have owed : q.nd.owedNs = [] := List.eq_nil_iff_forall_not_mem.mpr fun ⟨a, act⟩ owed =>
    timer (owed_deadline owed fun ⟨_, x, tested⟩ => by
      obtain ⟨d, tested⟩ := Option.isSome_iff_exists.mp tested
      obtain ⟨o, held, -, status⟩ := si.mem_of_test tested
      exact tests o held d status)
  have entries : ∀ a en, q.nd.cache a = some en → en.reach = .reachable ∨ en.reach = .stale := fun a en found => by
    have waits (reach) := timer (retrans_deadline si found reach (by simp [owed]) (by simp [owed]))
    cases reach : en.reach with
    | reachable => exact .inl rfl
    | stale => exact .inr rfl
    | delay => exact (timer (delay_deadline si found reach)).elim
    | incomplete => exact (waits (.inl reach)).elim
    | probe => exact (waits (.inr reach)).elim
  have routers : ∀ a, q.nd.routers a = none := fun a => Option.eq_none_iff_forall_ne_some.mpr fun d listed =>
    no (List.mem_append_right _ (List.mem_filterMap.mpr ⟨a, si.routers_dom a d listed, listed⟩))
  obtain ⟨ext, fin, post⟩ := sim_finish_quiescent si told answered owed tests entries routers
  exact ⟨ext, fin, post.own, post.from_at, post.runs, post.done⟩

/-- For the link that only answers known sources: its own events finish what is left. -/
theorem sim_finish (knownSources : c.answerOnlyKnownNs = true) (hroom : ∀ k, c.resolutionOwedUp = some k → 0 < k)
    (si : SimInv c dom rdom q t) : ∃ ext fin, SimFinishPost c q t ext fin := by
  induction left : simRank dom q + simRouters rdom q using Nat.strong_induction_on generalizing q t with
  | _ _ ih =>
  subst left
  have goes_on {q₁ next es q'} (same : simRank dom q₁ + simRouters rdom q₁ = simRank dom q + simRouters rdom q)
      (step : SimProgress c dom rdom q₁ next es q') : ∃ ext fin, SimFinishPost c q₁ next ext fin := by
    obtain ⟨ext, fin, post⟩ := ih _ (same ▸ step.less) step.inv rfl
    exact ⟨_, fin, step.finish post⟩
  cases told : q.nd.owedUp with
  | cons u rest =>
    obtain ⟨es, q', post⟩ := sim_step_up si told
    exact goes_on rfl { post with less := by rw [simRouters_eq_of post.routers_eq]; have := post.rank_lt; omega }
  | nil =>
  cases answered : q.nd.owedNa with
  | cons s rest =>
    obtain ⟨es, q', post⟩ := sim_step_answer knownSources si (s := s) (by simp [answered])
    exact goes_on rfl { post with
      from_at := post.from_time, less := by rw [simRouters_eq_of post.routers_eq]; have := post.rank_lt; omega }
  | nil =>
  by_cases none_ : simDeadlines dom q.nd ++ rdom.filterMap q.nd.routers = []
  · exact sim_finish_no_timer si told answered none_
  let next := max t (listMin _ none_)
  have settled : ¬ q.nd.Overdue c next := by
    rcases Nat.le_total (listMin _ none_) t with passed | waits
    · rw [show next = t from Nat.max_eq_left passed]
      exact fun over => si.not_overdue (.of_overdue over)
    · rw [show next = _ from Nat.max_eq_right waits]
      exact not_overdue_until si answered (listMin_le _ none_)
  have later : t ≤ next := Nat.le_max_left _ _
  obtain ⟨es, q', step⟩ := sim_fires hroom (si.started later settled) told answered (Nat.le_max_right _ _)
    (by rw [simDeadlines_started si]; exact listMin_mem _ none_)
  obtain ⟨ext, fin, post⟩ := goes_on (q₁ := started q next false) rfl step
  exact ⟨_, fin, post.started (si.clock_le.trans later) later si.ipv6_enabled si.missed_false settled⟩

end LinkLayerProgress
