import IpLayer.Lemmas.Id4.DrawsRun
import IpLayer.Top.Runs.GroupAtomic4
import IpLayer.Top.Runs.Places4

/-! # The routed host keeps the rule of its Identification counters

`RoutedIds` says what an event does to the counters. With it a step keeps what the counters owe to the datagrams drawn
(`RoutedIds.counted`), and so the rule `ipNativeRoutedRfc` has over them. `RoutedDrawsRun` is a run with its record,
and `CountedRun` one from any state, with the counters after each event. -/

open Aeneas.Std fictionet_layer_ip IpLayerHost IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {a : Draws4} {q q' : State} {i i' : Ids4}

/-- What the event `ev` from `st` to `st'` does to the counters, which it takes from `i` to `i'`. -/
abbrev RoutedIds (c₀ : Config) (st : IpEvolvedState) (i : Ids4) (ev : IpNativeRoutedEv) (st' : IpEvolvedState) (i' : Ids4) :
    Prop :=
  match ev with
  | .evolved (.normal ev) | .evolved (.routed ev ..) | .evolved (.taken ev ..) | .evolved (.routedWrap4 ev ..)
  | .evolved (.routedWrap6 ev ..) => IdsStep c₀ st.q i ev st'.q i'
  | .evolved (.configuredOut now f) => i.Step clockCap (counterOf c₀) ipChoices (st.q.owed ≠ [])
      ((owedDatagram4 ipChoices f).toList.map fun d => (now, (st.hostConfig c₀).mdl, d)) (.out now f) i'
  | .evolved (.configuredExpire4 _ _ owe) | .orderedExpire4 _ _ owe => IdsOwe c₀ st.q.owed i owe i'
  | .evolved (.groupOut now ..) => i.Idle i' ∧ i'.now = now ∧ 0 < (st.hostConfig c₀).mdl
  | .inHost _ ev _ => IdsStep c₀ st.q i ev st'.q i'
  | _ => i.Idle i'

/-- A host that owes nothing has no place that waits. -/
private theorem owed_of_waiting (places : Places4 ipChoices q a) (p : Nat) (waits : some p ∈ a.waiting) : q.owed ≠ [] := by
  rintro none_
  unfold Places4 at places
  rw [none_, List.forall₂_nil_left_iff] at places
  simp [places] at waits

/-- A step that does not set the host keeps what the counters owe, whatever its configuration. -/
private theorem counted_plain {H : Hosts} {cfg : HostConfig} {e : Ev} (ordinary : ¬ e.Reconfig)
    (step : StepAnyIds4 cfg ipChoices q e q') (places : Places4 ipChoices q a) (ids : IdsStep c₀ q i e q' i')
    (h : i.Counted clockCap (counterOf c₀) a) :
    i'.Counted clockCap (counterOf c₀) (a.next H ipChoices q e q') := by
  let fixed (st : State) : State := { st with six := q.six.onlyHeld }
  rw [← draws4_next_plain (H := .fixed cfg) (q := q) (q' := q') (q₁ := fixed q) (q₁' := fixed q') ordinary rfl rfl rfl rfl]
  exact h.step places (step.hostFixed ordinary) ids

/-- So does one with an address the host only takes in. -/
private theorem counted_taken {H : Hosts} {wide cfg : HostConfig} {e : Ev} {q₁ : State} (ordinary : ¬ e.Reconfig)
    (step : TakenStep wide cfg ipChoices { q with sent4 := [] } e q₁) (places : Places4 ipChoices q a)
    (ids : IdsStep c₀ q i e { q₁ with sent4 := q.sent4 ++ q₁.sent4 } i') (h : i.Counted clockCap (counterOf c₀) a) :
    i'.Counted clockCap (counterOf c₀) (a.next H ipChoices q e { q₁ with sent4 := q.sent4 ++ q₁.sent4 }) := by
  cases error : hasTakenRule e with
  | false => exact counted_plain ordinary (.of_empty (takenStep_plain error step)) places ids h
  | true =>
    rw [draws4_next_error error]
    cases e with
    | reject6 | handBack6 | completeReasmReject6 | refused => exact ids.2.2.counted ids.1 ids.2.1 (owed_of_waiting places) h
    | _ => cases error

/-- **Every step of the routed host keeps what the counters owe to the datagrams drawn.** -/
theorem RoutedIds.counted {ev : IpNativeRoutedEv} (ids : RoutedIds c₀ st i ev st' i')
    (step : IpNativeRoutedStep c₀ st ev st') (places : Places4 ipChoices st.q a)
    (h : i.Counted clockCap (counterOf c₀) a) :
    i'.Counted clockCap (counterOf c₀) (st.routedDraws4 c₀ ev st' a) := by
  have owes {owe : List StackBoundary.Frame} (one : IdsOwe c₀ st.q.owed i owe i') :=
    one.2.2.counted one.1 one.2.1 (owed_of_waiting places) h
  have idle (same : i.Idle i') : i'.Counted clockCap (counterOf c₀) a := by
    rw [Ids4.Counted, same.counters, same.left]; exact h.advance same.now
  have kept (same : i.Idle i') {stays : Bool → StackBoundary.Frame → Prop} :
      i'.Counted clockCap (counterOf c₀) { a with waiting := eachWaiting stays st.q.owed a.waiting } :=
    (idle same).forget (eachWaiting_sublist stays st.q.owed a.waiting)
  cases ev with
  | orderedExpire4 => exact owes ids
  | routedRedirect4 => exact idle ids
  | inHost now ev =>
    obtain ⟨start, q, move, is⟩ := step.inside
    by_cases out : ∃ t f, ev = .out t f
    · obtain ⟨t, f, rfl⟩ := out
      obtain ⟨before, w, mid, after, waiting, first, -⟩ := move.place places (st' := st') (by rw [is])
      change i'.Counted _ _ ((st.insideFirst c₀ now _ a).out _)
      subst is
      rw [first]
      exact h.leaves waiting (by rw [List.drop_left]; exact takenStep_out_sent move.step) ids
    · have ⟨same, none_⟩ := move.stays fun t f is => out ⟨t, f, is⟩
      rw [routedDraws4_inHost fun t f is => out ⟨t, f, is⟩, draws4_next_plain (H' := st.hosts c₀)
        (q := start.state st.q) (q₁' := st'.q) (q' := { q with sent4 := st.q.sent4 ++ q.sent4 }) move.ordinary same.symm rfl
        (by rw [is, none_, List.append_nil]) (by rw [is])]
      subst is
      exact counted_taken move.ordinary move.step (by change List.Forall₂ _ start.owed _; rw [same]; exact places)
        (by change i.Step _ _ _ (start.owed ≠ []) _ ev i'; rw [same]; exact ids) h
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev => obtain ⟨⟨_, _, host, rfl⟩, -⟩ := step; exact h.step places host ids
    | routed ev =>
      obtain ⟨_, ordinary, _, _, _, _, one, rfl⟩ := step
      exact counted_plain ordinary (anyIds4_iff.1 one) places ids h
    | taken ev =>
      obtain ⟨_, ordinary, _, _, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := step
      exact counted_taken ordinary one places ids h
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := step
      have kept := counted_plain (H := st.hosts c₀) id (anyIds4_iff.1 one) places ids h
      exact kept
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := step
      have kept := counted_plain (H := st.hosts c₀) id (.of_step one) places ids h
      exact kept
    | setting ev =>
      cases ev with
      | anyIp => exact kept ids
      | group | timeout => exact idle ids
    | configuredOut now f =>
      obtain ⟨_, queue, _, _, _, _, rfl⟩ := step
      exact h.out (waits := st.q.owed ≠ []) places queue ids
    | configuredOutUnsent => exact (idle ids).forget (List.drop_sublist _ _)
    | groupOut =>
      obtain ⟨_, ⟨_, _, _, rfl⟩, _, rfl⟩ := step
      obtain ⟨same, rfl, alive⟩ := ids
      exact (idle same).sendAtomic (fun _ => MulticastCall.frameFrom_atomic _ _ _) alive
    | groupOutUnsent => exact idle ids
    | configuredExpire4 => exact owes ids
    | commit | configuredReconfig6 => exact kept ids

/-- A run of the routed host from a start that meets `ctor`, with its record of draws, which keeps the rule of its
counters and leaves them at `i`. -/
def RoutedDrawsRun (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix)
    (ctor : State → Prop) (i : Ids4) (log : List IpNativeRoutedEv) (st : IpEvolvedState) : Prop :=
  ∃ a, Rfc.Runs (fun p => ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor p.1 ∧ p.2 = {}) (RoutedDraws4 (countedIds4 c₀) c₀) log (st, a) ∧
    i.Counted clockCap (counterOf c₀) a

variable {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : State → Prop}
  {log : List IpNativeRoutedEv}

/-- A start: nothing drawn, and every counter as it was made. -/
theorem RoutedDrawsRun.start (start : ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor st) (made : ∀ b, i.counters b = (0, 0)) :
    RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i [] st :=
  ⟨{}, .nil ⟨start, rfl⟩, .empty made⟩

private theorem startAny (p : IpEvolvedState × Draws4)
    (start : ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor p.1 ∧ p.2 = {}) : RoutedDraws4Start c₀ e4₀ g4 g6 six₀ p :=
  let ⟨⟨a, b, c, d, e, f, g, h, _⟩, none_⟩ := start
  ⟨⟨a, b, c, d, e, f, g, h, trivial⟩, none_⟩

/-- The run is one of the rules `ipNativeRoutedRfc`. -/
theorem RoutedDrawsRun.allowed (run : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i log st) :
    ∃ a, Rfc.Runs (RoutedDraws4Start c₀ e4₀ g4 g6 six₀) (RoutedDraws4 (countedIds4 c₀) c₀) log (st, a) ∧
      i.Counted clockCap (counterOf c₀) a :=
  let ⟨a, run, counted⟩ := run
  ⟨a, runs_start_imp startAny run, counted⟩

/-- One more step. -/
theorem RoutedDrawsRun.snoc {ev : IpNativeRoutedEv} (run : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i log st)
    (step : IpNativeRoutedStep c₀ st ev st') (ids : RoutedIds c₀ st i ev st' i') :
    RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i' (log ++ [ev]) st' := by
  obtain ⟨a, ran, counted⟩ := run
  have next := ids.counted step (routedPlaces4_runs (runs_start_imp startAny ran)) counted
  exact ⟨_, .snoc ran ⟨step, rfl, next.counted⟩, next⟩

/-- The host's clock advances between two events. -/
theorem RoutedDrawsRun.idle (run : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i log st) (idle : i.Idle i') :
    RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i' log st := by
  obtain ⟨a, run, counted⟩ := run
  exact ⟨a, run, by rw [Ids4.Counted, idle.counters, idle.left]; exact counted.advance idle.now⟩

/-- The run without its record. -/
theorem RoutedDrawsRun.runs (run : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i log st) :
    Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) log st := by
  obtain ⟨a, run, _⟩ := run
  generalize is : (st, a) = p at run
  obtain rfl : p.1 = st := is ▸ rfl
  clear is
  induction run with
  | nil start => exact .nil start.1
  | snoc _ step ih => exact .snoc ih step.1

/-- The same run, from any start of the rules. -/
theorem RoutedDrawsRun.runsAny (run : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i log st) :
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st :=
  let ⟨_, run, _⟩ := run.allowed
  ipNativeRoutedRfcIds4_allowed run

/-- A packet that may wait at the end of the log may wait in the state reached. -/
theorem RoutedDrawsRun.waits (run : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i log st) {b : Below}
    (control : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).controlOnly log b) :
    st.ControlOnlyAt c₀ ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest log) b := by
  obtain ⟨a, run, _⟩ := run.allowed
  rw [latest_of_time (r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) (r' := ipNativeRoutedRfcAnyIds4 c₀ e4₀ g4 g6 six₀) rfl]
  exact control (st, a) run

/-- The events `es` run the routed host from `st` to `st'` by steps `S`, and take the counters from `i` to `i'`. The clock
may go on after each of them. -/
inductive CountedRun (S : IpEvolvedState → IpNativeRoutedEv → IpEvolvedState → Prop) (c₀ : Config) (st : IpEvolvedState)
    (i : Ids4) : List IpNativeRoutedEv → IpEvolvedState → Ids4 → Prop
  | nil : CountedRun S c₀ st i [] st i
  | snoc {es ev st₁ st' i₁ i'} (run : CountedRun S c₀ st i es st₁ i₁) (step : S st₁ ev st')
      (ids : RoutedIds c₀ st₁ i₁ ev st' i') : CountedRun S c₀ st i (es ++ [ev]) st' i'
  | idle {es st' i₁ i'} (run : CountedRun S c₀ st i es st' i₁) (idle : i₁.Idle i') : CountedRun S c₀ st i es st' i'

/-- Such a run by the steps of the routed host. -/
abbrev RoutedIdsRun (c₀ : Config) := CountedRun (IpNativeRoutedStep c₀) c₀

variable {S T : IpEvolvedState → IpNativeRoutedEv → IpEvolvedState → Prop} {es fs : List IpNativeRoutedEv}
  {st₁ : IpEvolvedState} {i₁ : Ids4}

/-- One event. -/
theorem CountedRun.one {ev : IpNativeRoutedEv} (step : S st ev st') (ids : RoutedIds c₀ st i ev st' i') :
    CountedRun S c₀ st i [ev] st' i' := .snoc (es := []) .nil step ids

/-- The run without the counters. -/
theorem CountedRun.runs (run : CountedRun S c₀ st i es st' i') : Rfc.Runs (· = st) S es st' := by
  induction run with
  | nil => exact .nil rfl
  | snoc _ step _ ih => exact .snoc ih step
  | idle _ _ ih => exact ih

/-- The same run, by steps that allow more. -/
theorem CountedRun.mono (run : CountedRun S c₀ st i es st' i') (more : ∀ {a e b}, S a e b → T a e b) :
    CountedRun T c₀ st i es st' i' := by
  induction run with
  | nil => exact .nil
  | snoc _ step ids ih => exact .snoc ih (more step) ids
  | idle _ idle ih => exact .idle ih idle

/-- One run after another. -/
theorem CountedRun.append (run : CountedRun S c₀ st i es st₁ i₁) (next : CountedRun S c₀ st₁ i₁ fs st' i') :
    CountedRun S c₀ st i (es ++ fs) st' i' := by
  induction next with
  | nil => rw [List.append_nil]; exact run
  | snoc _ step ids ih => rw [← List.append_assoc]; exact .snoc ih step ids
  | idle _ idle ih => exact .idle ih idle

/-- The clock went on before the run. -/
theorem CountedRun.after (run : CountedRun S c₀ st i₁ es st' i') (idle : i.Idle i₁) : CountedRun S c₀ st i es st' i' :=
  (CountedRun.nil.idle idle).append run

/-- Events that leave the counters. -/
theorem CountedRun.still (run : Rfc.Runs (· = st) S es st') (still : ∀ e ∈ es, ∀ a b, RoutedIds c₀ a i e b i) :
    CountedRun S c₀ st i es st' i := by
  induction run with
  | nil start => exact start ▸ .nil
  | snoc _ step ih =>
    exact .snoc (ih fun e inside => still e (List.mem_append_left _ inside)) step (still _ (by simp) _ _)

/-- The events `es` after the run. -/
theorem RoutedDrawsRun.append (run : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i log st) (more : RoutedIdsRun c₀ st i es st' i') :
    RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i' (log ++ es) st' := by
  induction more with
  | nil => rw [List.append_nil]; exact run
  | snoc _ step ids ih => rw [← List.append_assoc]; exact ih.snoc step ids
  | idle _ idle ih => exact ih.idle idle

end IpLayerTop
