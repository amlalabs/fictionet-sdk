import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.Reassemble.ReasmUnitMut
import RfcFormIpHostDraws4
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.SpecFields.StepReasm
import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Lemmas.SpecFields.HostStep

/-! # Recoverability: draining `Whole.State.reasm` via `expireReasm4`/`expireReasm6`

This file: `DrainedPost`, `DrainPost`, `reasm_drain_recoverable_with_owe`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

private theorem max_deadline_ge
    (entries : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (t : Nat) :
    let t' := entries.foldl (fun acc e => max acc (e.2.deadline)) t
    t ≤ t' ∧ ∀ e ∈ entries, e.2.deadline ≤ t' := by
  induction entries generalizing t with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max t (a.2.deadline))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
    intro e he
    rcases he with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 e hmem

/-- Some entry of a nonempty table has the earliest deadline. -/
private theorem exists_min_deadline
    (l : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (h : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, x.2.deadline ≤ y.2.deadline := by
  induction l with
  | nil => exact absurd rfl h
  | cons a rest ih =>
    by_cases hr : rest = []
    · subst hr
      exact ⟨a, List.mem_cons_self, by simp⟩
    · obtain ⟨x, hx, hmin⟩ := ih hr
      by_cases hle : a.2.deadline ≤ x.2.deadline
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans hle (hmin y hy)
      · refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact hmin y hy

/-- Event `e` crosses no edge of the layer and is timed between `t0` and `T`. -/
structure QuietEvent (cfg : HostConfig) (ch : Whole.Choices) (t0 T : Nat) (e : Whole.Ev) : Prop where
  below_nil : (Whole.wholeAnyIds4 (.fixed cfg) ch).below e = []
  above_nil : (Whole.wholeAnyIds4 (.fixed cfg) ch).above e = []
  up_nil : (Whole.wholeAnyIds4 (.fixed cfg) ch).up e = []
  down_nil : (Whole.wholeAnyIds4 (.fixed cfg) ch).down e = []
  timed : ∃ te, (Whole.wholeAnyIds4 (.fixed cfg) ch).time e = some te ∧ t0 ≤ te ∧ te ≤ T

/-- The events that bring a host to rest: an owed frame leaves at `at_` or is dropped, a
reassembly ends at its deadline. -/
def Drains (at_ : Nat) : Whole.Ev → Prop
  | .out t _ => t = at_
  | .outTooBig _ _ | .expireReasm4 _ _ _ | .expireReasm6 _ _ _ => True
  | _ => False

/-- `Keep` of a log and the state it reaches is kept by the events that bring the
host to rest under the configuration `cfg`, `P` of each frame that becomes owed. -/
def DrainKeeps (H : Whole.Hosts) (cfg : HostConfig) (ch : Whole.Choices) (at_ : Nat)
    (P : StackBoundary.Frame → Prop) (Keep : List Whole.Ev → Whole.State → Prop) : Prop :=
  ∀ (l : List Whole.Ev) (q : Whole.State) (e : Whole.Ev) (q' : Whole.State), Keep l q → H.now q = cfg →
    Drains at_ e → Whole.HostStepAnyIds4 H ch q e q' → (∀ f ∈ e.owes, P f) → Keep (l ++ [e]) q'

/-- What draining the reassembly table of `q` by the events `ext` leaves: a run to `q'` on time, with
no reassembly left, only `P`-frames owed, and nothing else changed. -/
structure DrainedPost (H : Whole.Hosts) (cfg : HostConfig) (ch : Whole.Choices) (P : StackBoundary.Frame → Prop)
    (Keep : List Whole.Ev → Whole.State → Prop) (t0 T : Nat)
    (l : List Whole.Ev) (q : Whole.State)
    (ext : List Whole.Ev) (added : List StackBoundary.Frame) (q' : Whole.State) : Prop where
  runs : IpLayerRuns.Runs H ch (l ++ ext) q'
  keep : Keep (l ++ ext) q'
  on_time : IpLayerRuns.OnTimeLog H ch (l ++ ext)
  /-- Every added event crosses no edge of the layer and is timed between `t0` and `T`. -/
  ext_quiet : ∀ e ∈ ext, QuietEvent cfg ch t0 T e
  added_ok : ∀ f ∈ added, P f
  reasm_empty : q'.reasm = []
  owed_eq : q'.owed = q.owed ++ added
  paths_eq : q'.paths = q.paths
  errors6_eq : q'.errors6 = q.errors6
  sent4_eq : q'.sent4 = q.sent4
  sent6_eq : q'.sent6 = q.sent6
  sent6Frag_eq : q'.sent6Frag = q.sent6Frag
  six_eq : q'.six = q.six
  held_none : q'.held = none

/-- The expiry `ev` of the entry `(k, r)` at its deadline: a step to `q1` that owes `owe` (all `P`) and
crosses no edge of the layer. -/
private structure ExpiryStep (cfg : HostConfig) (ch : Whole.Choices) (P : StackBoundary.Frame → Prop)
    (q : Whole.State) (k : Key) (r : Reassembly) (ev : Whole.Ev) (owe : List StackBoundary.Frame)
    (q1 : Whole.State) : Prop where
  step : Whole.Step cfg ch q ev q1
  below_nil : (Whole.wholeAnyIds4 (.fixed cfg) ch).below ev = []
  above_nil : (Whole.wholeAnyIds4 (.fixed cfg) ch).above ev = []
  up_nil : (Whole.wholeAnyIds4 (.fixed cfg) ch).up ev = []
  down_nil : (Whole.wholeAnyIds4 (.fixed cfg) ch).down ev = []
  time_eq : (Whole.wholeAnyIds4 (.fixed cfg) ch).time ev = some (r.deadline)
  drains : ∀ at_, Drains at_ ev
  owes_eq : ev.owes = owe
  owe_ok : ∀ f ∈ owe, P f
  next_eq : q1 = { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)) }

/-- Expire the reassemblies one by one, the earliest deadline first, each at its own deadline (so no
other one is past its deadline at that moment): `OnTimeLog` stays, every event is timed between the
earliest deadline `t0` and the latest `T`, and nothing crosses the layer's edges. -/
private theorem drain_reasm_aux (H : Whole.Hosts) (cfg : HostConfig) (ch : Whole.Choices)
    (P : StackBoundary.Frame → Prop) (Keep : List Whole.Ev → Whole.State → Prop)
    {at_ : Nat} (keeps : DrainKeeps H cfg ch at_ P Keep) (t0 T : Nat) :
    ∀ (n : Nat) (l : List Whole.Ev) (q : Whole.State),
      q.reasm.length ≤ n →
      q.held = none → H.now q = cfg →
      IpLayerRuns.Runs H ch l q →
      Keep l q →
      IpLayerRuns.OnTimeLog H ch l →
      (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
      (∀ e ∈ q.reasm, t0 ≤ e.2.deadline ∧ e.2.deadline ≤ T) →
      (∀ k r, (k, r) ∈ q.reasm → (∃ s d p i, k = .v4 s d p i) → V4ExpirableWith cfg q.paths P r) →
      ∃ (ext : List Whole.Ev) (added : List StackBoundary.Frame) (q' : Whole.State),
        DrainedPost H cfg ch P Keep t0 T l q ext added q' := by
  intro n
  induction n with
  | zero =>
    intro l q hlen hheld _ hrun hkeep hlog _ _ _
    have hnil : q.reasm = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact ⟨[], [], q,
      { runs := by rw [List.append_nil]; exact hrun
        keep := by rw [List.append_nil]; exact hkeep
        on_time := by rw [List.append_nil]; exact hlog
        ext_quiet := fun _ h => nomatch h
        added_ok := fun _ h => nomatch h
        reasm_empty := hnil
        owed_eq := by simp
        paths_eq := rfl
        errors6_eq := rfl
        sent4_eq := rfl
        sent6_eq := rfl
        sent6Frag_eq := rfl
        six_eq := rfl
        held_none := hheld }⟩
  | succ n ih =>
    intro l q hlen hheld hH hrun hkeep hlog hunf hdl hv4
    by_cases hne : q.reasm = []
    · exact ⟨[], [], q,
        { runs := by rw [List.append_nil]; exact hrun
          keep := by rw [List.append_nil]; exact hkeep
          on_time := by rw [List.append_nil]; exact hlog
          ext_quiet := fun _ h => nomatch h
          added_ok := fun _ h => nomatch h
          reasm_empty := hne
          owed_eq := by simp
          paths_eq := rfl
          errors6_eq := rfl
          sent4_eq := rfl
          sent6_eq := rfl
          sent6Frag_eq := rfl
          six_eq := rfl
          held_none := hheld }⟩
    obtain ⟨⟨k, r⟩, hmem, hmin⟩ := exists_min_deadline q.reasm hne
    have hunf_r : ¬ ∃ n z, Finished r n z := hunf (k, r) hmem
    obtain ⟨hdl_lo, hdl_hi⟩ := hdl (k, r) hmem
    have hfilt_len : (q.reasm.filter (fun p => decide (p.1 ≠ k))).length ≤ n := by
      have hlt : (q.reasm.filter (fun p => decide (p.1 ≠ k))).length < q.reasm.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨(k, r), hmem, by simp⟩
      omega
    have hstep_ex : ∃ (ev : Whole.Ev) (owe : List StackBoundary.Frame) (q1 : Whole.State),
        ExpiryStep cfg ch P q k r ev owe q1 := by
      cases hk : k with
      | v4 s d p i =>
        subst hk
        rcases hv4 (.v4 s d p i) r hmem ⟨s, d, p, i, rfl⟩ with hsil | hreply
        · refine ⟨.expireReasm4 (r.deadline) (.v4 s d p i) [], [], _,
            { step := ?_, drains := fun _ => trivial, owes_eq := rfl, below_nil := rfl, above_nil := rfl,
              up_nil := rfl, down_nil := rfl,
              time_eq := rfl, owe_ok := (fun _ h => nomatch h), next_eq := rfl }⟩
          refine Whole.StepExpireReasm4Facts.step (r := r)
            { mem := hmem, key_v4 := ⟨s, d, p, i, rfl⟩, timed_out := Nat.le_refl _, unfinished := hunf_r,
              reply := Or.inl ⟨rfl, ?_⟩, state_eq := ?_ }
          · rcases hsil with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
          · cases q; simp_all
        · obtain ⟨hrep⟩ := hreply
          refine ⟨.expireReasm4 (r.deadline) (.v4 s d p i) hrep.owe, hrep.owe, _,
            { step := ?_, drains := fun _ => trivial, owes_eq := rfl, below_nil := rfl, above_nil := rfl,
              up_nil := rfl, down_nil := rfl,
              time_eq := rfl, owe_ok := hrep.owe_ok, next_eq := rfl }⟩
          refine Whole.StepExpireReasm4Facts.step (r := r)
            { mem := hmem, key_v4 := ⟨s, d, p, i, rfl⟩, timed_out := Nat.le_refl _, unfinished := hunf_r,
              reply := Or.inr (Whole.ExpireReasm4Reply.reply hrep.owe_ne
                { zero_eq := hrep.zero_eq, not_abandoned := hrep.not_abandoned, owed_about := hrep.owed_about,
                  cut := hrep.cut, carries := hrep.carries,
                  response := hrep.response }),
              state_eq := ?_ }
          cases q; simp_all
      | v6 s d i =>
        subst hk
        refine ⟨.expireReasm6 (r.deadline) (.v6 s d i) none, [], _,
          { step := ?_, drains := fun _ => trivial, owes_eq := rfl, below_nil := rfl, above_nil := rfl, up_nil := rfl,
            down_nil := rfl,
            time_eq := rfl, owe_ok := (fun _ h => nomatch h), next_eq := rfl }⟩
        refine Whole.StepExpireReasm6Facts.step (r := r)
          { mem := hmem, key_v6 := ⟨s, d, i, rfl⟩, timed_out := Nat.le_refl _, unfinished := hunf_r,
            reply := trivial, state_eq := ?_ }
        cases q; simp_all [Whole.State.owe]
    obtain ⟨ev, owe, q1, hexp⟩ := hstep_ex
    have hstep := hexp.step
    have htm := hexp.time_eq
    have hq1 := hexp.next_eq
    have hnr : ¬ ev.Reconfig := by
      intro hr
      rw [Whole.time_reconfig (H := .fixed cfg) hr] at htm
      cases htm
    have hstep1 : Whole.HostStepAnyIds4 H ch q ev q1 :=
      Whole.hostStepAnyIds4_of_hostStep ((Whole.hostStep_iff hnr).2 (hH ▸ hstep))
    have hrun1 : IpLayerRuns.Runs H ch (l ++ [ev]) q1 := Machines.Rfc.Runs.snoc hrun hstep1
    have hkeep1 : Keep (l ++ [ev]) q1 :=
      keeps l q ev q1 hkeep hH (hexp.drains at_) hstep1 (hexp.owes_eq ▸ hexp.owe_ok)
    have hsix1 : q1.six = q.six := by rw [hq1]
    have hlog1 : IpLayerRuns.OnTimeLog H ch (l ++ [ev]) := by
      refine IpLayerRuns.onTimeLog_snoc hlog hrun ?_
      intro t ht hov
      obtain ⟨k', r', hov⟩ := hov.fields
      have hlt := hov.past_deadline
      rw [show (Whole.wholeAnyIds4 H ch).time ev = _ from htm, Option.some.injEq] at ht
      have := hmin (k', r') hov.mem
      simp only at this
      omega
    have hunf1 : ∀ e ∈ q1.reasm, ¬ ∃ n z, Finished e.2 n z := by
      intro e he; rw [hq1] at he
      exact hunf e (List.mem_of_mem_filter he)
    have hdl1 : ∀ e ∈ q1.reasm, t0 ≤ e.2.deadline ∧ e.2.deadline ≤ T := by
      intro e he; rw [hq1] at he
      exact hdl e (List.mem_of_mem_filter he)
    have hv4_1 : ∀ k' r', (k', r') ∈ q1.reasm → (∃ s d p i, k' = .v4 s d p i) →
        V4ExpirableWith cfg q1.paths P r' := by
      intro k' r' hmem' hk'
      rw [hq1] at hmem' ⊢
      exact hv4 k' r' (List.mem_of_mem_filter hmem') hk'
    obtain ⟨ext, added, q', hrest⟩ :=
      ih (l ++ [ev]) q1 (by rw [hq1]; exact hfilt_len) (by rw [hq1]; exact hheld) (by rw [hq1]; exact hH)
        hrun1 hkeep1 hlog1 hunf1 hdl1 hv4_1
    refine ⟨ev :: ext, owe ++ added, q',
      { runs := ?_
        keep := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrest.keep
        on_time := ?_
        ext_quiet := ?_
        added_ok := ?_
        reasm_empty := hrest.reasm_empty
        owed_eq := ?_
        paths_eq := by rw [hrest.paths_eq, hq1]
        errors6_eq := by rw [hrest.errors6_eq, hq1]
        sent4_eq := by rw [hrest.sent4_eq, hq1]
        sent6_eq := by rw [hrest.sent6_eq, hq1]
        sent6Frag_eq := by rw [hrest.sent6Frag_eq, hq1]
        six_eq := by rw [hrest.six_eq, hsix1]
        held_none := hrest.held_none }⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrest.runs
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrest.on_time
    · intro e he
      rcases List.mem_cons.mp he with rfl | hmem'
      · exact { below_nil := hexp.below_nil, above_nil := hexp.above_nil, up_nil := hexp.up_nil,
                down_nil := hexp.down_nil, timed := ⟨_, htm, hdl_lo, hdl_hi⟩ }
      · exact hrest.ext_quiet e hmem'
    · intro f hf
      rcases List.mem_append.mp hf with h1 | h2
      · exact hexp.owe_ok f h1
      · exact hrest.added_ok f h2
    · rw [hrest.owed_eq, hq1, List.append_assoc]

/-- What draining the reassembly table of `q` from time `t` leaves: some `T ≥ t` and the events `ext`
timed between `t` and `T`, with no reassembly left, only `P`-frames owed, and nothing else changed. -/
structure DrainPost (H : Whole.Hosts) (cfg : HostConfig) (ch : Whole.Choices) (P : StackBoundary.Frame → Prop)
    (Keep : List Whole.Ev → Whole.State → Prop)
    (l : List Whole.Ev) (q : Whole.State) (t T : Nat)
    (ext : List Whole.Ev) (added : List StackBoundary.Frame) (q' : Whole.State) : Prop where
  t_le : t ≤ T
  runs : IpLayerRuns.Runs H ch (l ++ ext) q'
  keep : Keep (l ++ ext) q'
  on_time : IpLayerRuns.OnTimeLog H ch (l ++ ext)
  /-- Every added event crosses no edge of the layer and is timed between `t` and `T`. -/
  ext_quiet : ∀ e ∈ ext, QuietEvent cfg ch t T e
  added_ok : ∀ f ∈ added, P f
  reasm_empty : q'.reasm = []
  owed_eq : q'.owed = q.owed ++ added
  paths_eq : q'.paths = q.paths
  errors6_eq : q'.errors6 = q.errors6
  sent4_eq : q'.sent4 = q.sent4
  sent6_eq : q'.sent6 = q.sent6
  sent6Frag_eq : q'.sent6Frag = q.sent6Frag
  six_eq : q'.six = q.six
  held_none : q'.held = none

/-- A drain of the reassembly table of `q` from time `t`: the latest deadline `T`, the events `ext`, the
frames `added` and the state `q'` they leave, and what they meet. -/
structure Drained (H : Whole.Hosts) (cfg : HostConfig) (ch : Whole.Choices) (P : StackBoundary.Frame → Prop)
    (Keep : List Whole.Ev → Whole.State → Prop)
    (l : List Whole.Ev) (q : Whole.State) (t : Nat) : Type where
  T : Nat
  ext : List Whole.Ev
  added : List StackBoundary.Frame
  q' : Whole.State
  post : DrainPost H cfg ch P Keep l q t T ext added q'

/-- General reassembly drain: a run's state `q` with `q.held = none`, every slot unfinished and not past
its deadline at `t` (`t ≤ deadline`), and IPv4 slots expirable with `P`-frames: expiring the
slots in order of deadline, each at its own deadline, empties `q.reasm`, keeps the log on time, and
appends only `P`-satisfying frames to `q.owed`. Every event is timed at some `te` with `t ≤ te ≤ T`. -/
theorem reasm_drain_recoverable_with_owe (H : Whole.Hosts) (cfg : HostConfig) (ch : Whole.Choices)
    (P : StackBoundary.Frame → Prop) (Keep : List Whole.Ev → Whole.State → Prop)
    {at_ : Nat} (keeps : DrainKeeps H cfg ch at_ P Keep) (l : List Whole.Ev) (q : Whole.State) (t : Nat)
    (hheld : q.held = none) (hH : H.now q = cfg)
    (hrun : IpLayerRuns.Runs H ch l q) (hkeep : Keep l q)
    (hlog : IpLayerRuns.OnTimeLog H ch l)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hdl : ∀ e ∈ q.reasm, t ≤ e.2.deadline)
    (hv4 : ∀ k r, (k, r) ∈ q.reasm → (∃ s d p i, k = .v4 s d p i) → V4ExpirableWith cfg q.paths P r) :
    Nonempty (Drained H cfg ch P Keep l q t) := by
  obtain ⟨ht_le, hbound⟩ := max_deadline_ge q.reasm t
  obtain ⟨ext, added, q', hdrain_post⟩ :=
    drain_reasm_aux H cfg ch P Keep keeps t (q.reasm.foldl (fun acc e => max acc (e.2.deadline)) t)
      q.reasm.length l q (Nat.le_refl _) hheld hH hrun hkeep hlog hunf
      (fun e he => ⟨hdl e he, hbound e he⟩) hv4
  exact ⟨{ T := _, ext := ext, added := added, q' := q', post := { hdrain_post with t_le := ht_le } }⟩

end Engine

end IpLayerReassemble
