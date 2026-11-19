import Http3EngineRefines.Drive

/-! # Witness: the engine is not vacuous

From the engine `new` returns, under a valid configuration, `handle` takes
the startup turn (the control stream's open request) and then the
provider's drain of that request, and the two steps are the spec's `Run`
from `initial`. Both follow from `handle_refines` and `new_starts`: a
refusal would need the spec to have no step, or a successor beyond the
capacity floor `new` checked. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-- The spec state after the startup turn from `initial`. -/
abbrev afterStartup (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.flushFeedback (Http3Engine.requestStartup (Http3Engine.initial c n))

theorem startup_step (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Http3Engine.Step c (Http3Engine.initial c n) .sendOpportunity (afterStartup c n) := by
  refine Or.inl ⟨rfl, by simp [Http3Engine.InputReady, Http3Engine.initial], _, _,
    .core _ (.startup _), Or.inl rfl, ?_⟩
  simp [Http3Engine.closeNotifications, Http3Engine.flushFeedback, Http3Engine.requestStartup,
    Http3Engine.requestCritical, Http3Engine.nextCritical, Http3Engine.initial]

theorem afterStartup_lower (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (afterStartup c n).lower = [.requestOpen ⟨0, 0, .uni⟩] ∧ (afterStartup c n).upper = [] ∧
      (afterStartup c n).closed = false ∧ (afterStartup c n).localControl = none := by
  simp [Http3Engine.flushFeedback, Http3Engine.requestStartup, Http3Engine.requestCritical,
    Http3Engine.nextCritical, Http3Engine.initial, Http3Engine.criticalRequest, Http3Engine.Critical.ticket]

theorem afterStartup_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (afterStartup c n) := by
  have fl := floor.1
  unfold Output.startupCharge at fl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Output.applicationCharge, Output.mandatoryCharge, Output.applicationItems, Admission.charge,
      Output.Mandatory, Output.lower,
      Output.deferred, Http3Engine.flushFeedback, Http3Engine.requestStartup, Http3Engine.requestCritical,
      Http3Engine.nextCritical, Http3Engine.initial, Http3Engine.criticalRequest, Http3Engine.Critical.ticket,
      Http3Engine.Lower.epochBarrier, Http3Engine.outstandingStorage]
  omega

/-- The provider's drain of the open request, after the startup turn. -/
abbrev afterDrain (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { afterStartup c n with lower := (afterStartup c n).lower.drop 1, upper := (afterStartup c n).upper.drop 0 }

theorem drain_step (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Http3Engine.Step c (afterStartup c n) (.drain 1 0) (afterDrain c n) := by
  obtain ⟨hl, hu, _, _⟩ := afterStartup_lower c n
  refine Or.inr ⟨1, 0, rfl, by rw [hl]; simp, by simp, fun _ _ => ?_, rfl⟩
  rw [hl]; simp [Http3Engine.StartupOutput]

/-- The drain only takes queued items: within any capacity `afterStartup`
fits, `afterDrain` fits. -/
theorem afterDrain_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (b : Output.Bounded cap (afterStartup c n)) : Output.Bounded cap (afterDrain c n) := by
  obtain ⟨hl, hu, _, _⟩ := afterStartup_lower c n
  obtain ⟨_, m, _, o⟩ := b
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hl, Output.applicationCharge, Admission.charge]
  · simp only [hl, List.drop_succ_cons, List.drop_zero] at m ⊢
    simp only [Output.mandatoryCharge, Admission.charge, List.filter_nil, List.map_nil, List.sum_nil,
      Nat.zero_add] at m ⊢
    have : Output.deferred (afterDrain c n) = Output.deferred (afterStartup c n) := rfl
    rw [this]; omega
  · simp [hu]
  · exact o

/-- The drain adds no command: its queue is shorter than before. -/
theorem drain_adds_nothing (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (added : List Http3Engine.Lower)
    (produced : (afterDrain c n).lower = (afterStartup c n).lower ++ added) : False := by
  obtain ⟨hl, _, _, _⟩ := afterStartup_lower c n
  have := congrArg List.length produced
  simp [hl] at this

/-- The provider's drain of the open request has one result. -/
theorem drain_successor (c : Http3Engine.Config) (n : Http3Engine.Negotiated) {after : Http3Engine.Connection}
    (step : Http3Engine.Step c (afterStartup c n) (.drain 1 0) after) : after = afterDrain c n := by
  obtain ⟨_, _, hcl, _⟩ := afterStartup_lower c n
  rcases step with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ | ⟨l, u, he, _, _, _, rfl⟩
  · have core : intermediate = afterDrain c n := by
      cases result with
      | core next valid => cases valid; rfl
      | escalate next _ error valid live detected kind =>
        cases valid
        obtain ⟨added, produced, _⟩ := detected
        exact (drain_adds_nothing c n added produced).elim
      | errorResponse next _ r status fields sec clean valid live detected =>
        cases valid
        obtain ⟨added, produced, _⟩ := detected
        exact (drain_adds_nothing c n added produced).elim
      | finalInsteadOfContinue next base response _ fields sec body valid continued =>
        cases valid
        exact (drain_adds_nothing c n _ continued).elim
      | otherOversizedStatus next _ r status fields sec added valid found produced oversized =>
        cases valid
        exact (drain_adds_nothing c n added produced).elim
      | cancelAfterReset _ r error input => cases input
    subst core
    have same : chosen = afterDrain c n := by
      rcases choices with same | ⟨old, fresh, produced, _, _, rfl⟩
      · exact same
      · exact (drain_adds_nothing c n old produced).elim
    subst same
    unfold Http3Engine.closeNotifications
    simp [hcl]
  · cases he; rfl

/-- A refused event whose spec step is unique and within the capacity is
impossible: `handle` takes it. -/
theorem taken_of_step {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER} {a a1 : Http3Engine.Connection}
    {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event} (h : Rel c s a) (he : EventRel ev e)
    (step : Http3Engine.Step c a e a1)
    (unique : ∀ a', Http3Engine.Step c a e a' → a' = a1)
    (bounded : Output.Bounded (capacity s.config) a1) :
    ∃ s', Http3.handle s ev = ok (.Ok (), s') ∧ Rel c s' a1 := by
  obtain ⟨out, ho, hd⟩ := handle_refines h he
  obtain ⟨res, s'⟩ := out
  cases res with
  | Ok u =>
    obtain ⟨-, a', st, rel⟩ := hd
    rw [unique a' st] at rel
    exact ⟨s', ho, rel⟩
  | Err r =>
    obtain ⟨_, ⟨nostep, _⟩ | ⟨⟨a', st, unb⟩, _⟩⟩ := hd
    · exact absurd ⟨a1, step⟩ nostep
    · rw [unique a' st] at unb
      exact absurd bounded unb

/-- One taken step whose spec successor `a1` is named by the step theorem
itself (`prepare_live` returned this plan for it), for steps with wire
choices, where the spec has more than one successor: from a related live
state, an input `InputReady` admits whose successor is within the
capacity is taken to a state related to `a1`. -/
theorem handle_taken {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER} {a a1 : Http3Engine.Connection}
    {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event} {t : fictionet_engine_http3.Transition}
    {ch : fictionet_engine_http3.Charge} (h : Rel c s a) (closed : a.closed = false) (he : EventRel ev e)
    (lv : Live ev) (ready : Http3Engine.InputReady c a e)
    (hp : Http3.prepare_live s ev = ok (some (t, ch))) (charge : ChargeOf ch a1)
    (commit : Within ch (capacity s.config) →
      ∃ s', Http3.commit s t = ok s' ∧ s'.config = s.config ∧ Rel c s' a1)
    (bounded : Output.Bounded (capacity s.config) a1) :
    ∃ s', Http3.handle s ev = ok (.Ok (), s') ∧ Rel c s' a1 := by
  have hc : s.closed = false := by rw [← h.closed]; exact closed
  obtain ⟨b, hb, hbi⟩ := input_ready_spec h.toCore he
  have hbt : b = true := hbi.mpr ready
  subst hbt
  have hprep : Http3.prepare s ev = ok (some (t, ch)) := by
    cases ev with
    | Drain l u => exact absurd lv (by simp [Live])
    | _ => simp only [Http3.prepare, hc, Bool.false_eq_true, ↓reduceIte, hb, bind_ok, hp]
  have wi : Within ch (capacity s.config) := (within_iff charge).mpr bounded
  obtain ⟨s', hs', -, rel⟩ := commit wi
  obtain ⟨r, hr, hri⟩ := reserve_spec s ch
  have hrt : r = true := hri.mpr wi
  subst hrt
  exact ⟨s', by simp [Http3.handle, hprep, hr, hs'], rel⟩

/-- The witness run: `new`, the startup turn, the provider's drain. Every
step is taken, and the engine's run is the spec's `Run` from `initial`. -/
theorem witness_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s1 s2, Http3.handle s .SendOpportunity = ok (.Ok (), s1) ∧
      Http3.handle s1 (.Drain 1#u64 0#u64) = ok (.Ok (), s2) ∧ s2.config = cfg ∧
      Rel c s2 (afterDrain c n) ∧
      Http3Engine.Run c (Http3Engine.initial c n) [.sendOpportunity, .drain 1 0] (afterDrain c n) := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := ROWS) (LOWER := LOWER) (UPPER := UPPER) hc n setup attempted accepted remembered
  rw [started] at ho
  simp only [ok.injEq] at ho
  subst ho
  obtain ⟨hcfg, rel, floor, _⟩ := hs
  have b1 : Output.Bounded (capacity s.config) (afterStartup c n) := by
    rw [hcfg]; exact afterStartup_bounded n floor
  obtain ⟨s1, h1, rel1⟩ := taken_of_step rel (ev := .SendOpportunity) rfl
    (startup_step c n) (fun _ st => Http3Engine.Interface.startup_successor st) b1
  obtain ⟨s2, h2, rel2⟩ := taken_of_step rel1 (ev := .Drain 1#u64 0#u64) rfl
    (drain_step c n) (fun _ st => drain_successor c n st) (afterDrain_bounded n rel1.bounded)
  have c2 : s2.config = cfg :=
    (handle_config rel1 (ev := .Drain 1#u64 0#u64) rfl h2).trans
      ((handle_config rel (ev := .SendOpportunity) rfl h1).trans hcfg)
  exact ⟨s1, s2, h1, h2, c2, rel2,
    .cons _ _ _ _ _ (startup_step c n) (.cons _ _ _ _ _ (drain_step c n) (.nil _))⟩


/-! ## A concrete engine

The spec's example client (`Examples.config`: two local settings, a field
section limit of 16384, three unidirectional streams), with mandatory
capacity 11 (the floor: eight startup items, two settings, one decoder
instruction), upper capacity 16386 in 16 notification slots (one advertised
field delivery and a tunnel notice), and an application budget of two units
in one command slot (the floor's request open, with a unit to spare, so an
allocation refused for its slot is not refused for its charge). `new`
returns an engine, and the witness run goes through. -/

def exampleConfig : fictionet_engine_http3.Config where
  role := .Client
  decoder_required := false
  settings_count := 2#u64
  field_max := 16384#u64
  capacity := { lower := 2#u64, upper := 16386#u64, outstanding := 0#u64, mandatory := 11#u64, lower_items := 1#u64, upper_items := 16#u64 }
  max_bidirectional := 0#u64
  bidirectional_credit := 0#u64
  max_unidirectional := 3#u64
  unidirectional_credit := 1024#u64
  push_wait := 1#u64
  idle_timeout := 1000#u64
  maximum_remembered_pushes := 1#u64
  maximum_unknown_bytes := 1024#u64
  maximum_local_streams := 1024#u64
  idempotent_empty := false
  table_capacity_bytes := 0#u64
  blocked_streams_max := 0#u64

theorem exampleConfig_rel : ConfigRel exampleConfig Http3Engine.Examples.config where
  role := rfl
  decoder := by decide
  settings := rfl
  fieldMax := by decide
  maxBidirectional := rfl
  bidirectionalCredit := rfl
  maxUnidirectional := rfl
  unidirectionalCredit := rfl
  pushWait := rfl
  idleTimeout := rfl
  rememberedPushes := rfl
  unknownBytes := rfl
  localStreams := rfl
  idempotent := by simp [Http3Engine.Examples.config, exampleConfig]
  table := by decide
  blocked := by decide

/-- `new` returns the example engine at the sizes the configuration needs. -/
theorem example_new : ∃ s : Engine 1030#usize 12#usize 16#usize,
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := 1030#usize) (LOWER := 12#usize) (UPPER := 16#usize)
    exampleConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered
  cases o with
  | some s => exact ⟨s, ho⟩
  | none =>
    exfalso
    apply hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ScalarValid, Http3Engine.Examples.config]
    · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨?_, ?_, ?_, by decide, by decide⟩
      · simp [Output.startupCharge, capacity, exampleConfig, Http3Engine.Examples.config]
      · simp only [Output.receiveCharge, capacity, exampleConfig]
        decide
      · simp only [Output.receiveItems, capacity, exampleConfig]
        decide
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩

/-- The witness run on the example engine. -/
theorem example_run : ∃ (s s1 s2 : Engine 1030#usize 12#usize 16#usize),
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) ∧
    Http3.handle s .SendOpportunity = ok (.Ok (), s1) ∧
    Http3.handle s1 (.Drain 1#u64 0#u64) = ok (.Ok (), s2) ∧
    Http3Engine.Run Http3Engine.Examples.config
      (Http3Engine.initial Http3Engine.Examples.config Http3Engine.Examples.negotiated)
      [.sendOpportunity, .drain 1 0] (afterDrain Http3Engine.Examples.config Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_new
  obtain ⟨s1, s2, h1, h2, _, _, run⟩ := witness_run exampleConfig_rel Http3Engine.Examples.negotiated
    noSetup rfl rfl examples_remembered s hs
  exact ⟨s, s1, s2, hs, h1, h2, run⟩

#print axioms example_run
#print axioms prepare_prepared
#print axioms handle_refines
#print axioms new_starts
#print axioms drive_dispatch
#print axioms witness_run

end Http3EngineRefines
