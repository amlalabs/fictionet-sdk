import Http3EngineRefines.Runs

/-! # Witness runs for the item counts (owner decision 6)

Each run goes from `new` through `handle` on the translated engine, every
state related to a named spec state, and is the spec's `Run` from
`initial`.

- `slots_run`: a client with its control stream open allocates a request
  stream (`handle … = ok (.Ok (), _)`; the spec state's `lower` holds one
  `requestOpen`, `applicationItems = 1`). A second allocation needs a second
  application slot: when the capacity has one slot, `handle` refuses it as
  `Busy` with the engine unchanged, while its charge fits. The mandatory
  decoder stream open is then still taken.
- `notices_run`: a client takes `serviceUnavailable` until every
  notification slot holds a notice; the next one is refused (`Pending`, a
  provider event) with the engine unchanged, while its charge fits.

`example_slots_run` and `example_notices_run` run both on the supported
example client (`exampleConfig`: 2 application units in 1 slot, 16386
units of notification charge in 16 slots). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-- A step adds only plain commands when every command of the successor is
plain. -/
theorem plain_of {a n : Http3Engine.Connection} (h : ∀ out ∈ n.lower, Plain out) :
    ∀ added, n.lower = a.lower ++ added → ∀ out ∈ added, Plain out :=
  fun added produced out m => h out (by rw [produced]; exact List.mem_append_right _ m)

/-! ## Application command slots -/

/-- The client after it allocated a request stream: one `requestOpen`. -/
def clientAllocated (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.allocate (controlSent c n 2) .bidi

/-- What a unidirectional allocation would make of it: two `requestOpen`s. -/
def clientBoth (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.allocate (clientAllocated c n) .uni

/-- The client after it asked for its decoder stream as well. -/
def clientDecoder (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.requestCritical (clientAllocated c n) .decoder

theorem allocated_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (clientAllocated c n).lower = [.requestOpen ⟨(controlSent c n 2).epoch, (controlSent c n 2).nextOpenTicket, .bidi⟩] ∧
      Output.applicationItems (clientAllocated c n).lower = 1 ∧
      Output.applicationCharge (clientAllocated c n).lower = 1 ∧
      (clientAllocated c n).closed = false := by
  simp [clientAllocated, Http3Engine.allocate, Http3Engine.emit, Http3Engine.applicationRequest, controlSent,
    controlOpened, Http3Engine.initial, Output.applicationItems, Output.applicationCharge, Output.Mandatory,
    Admission.charge, Output.lower]

theorem both_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Output.applicationItems (clientBoth c n).lower = 2 ∧
      Output.applicationCharge (clientBoth c n).lower = 2 ∧
      (clientBoth c n).closed = false := by
  simp [clientBoth, clientAllocated, Http3Engine.allocate, Http3Engine.emit, Http3Engine.applicationRequest,
    controlSent, controlOpened, Http3Engine.initial, Output.applicationItems, Output.applicationCharge,
    Output.Mandatory, Admission.charge, Output.lower]

theorem decoder_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Output.applicationItems (clientDecoder c n).lower = 1 ∧
      Output.applicationCharge (clientDecoder c n).lower = 1 ∧
      Output.mandatoryCharge (clientDecoder c n).lower = 1 ∧
      (clientDecoder c n).closed = false := by
  simp [clientDecoder, clientAllocated, Http3Engine.requestCritical, Http3Engine.criticalRequest,
    Http3Engine.Critical.ticket, Http3Engine.Lower.epochBarrier, Http3Engine.allocate, Http3Engine.emit,
    Http3Engine.applicationRequest, controlSent, controlOpened, Http3Engine.initial,
    Output.applicationItems, Output.applicationCharge, Output.mandatoryCharge, Output.Mandatory,
    Admission.charge, Output.lower]

theorem alloc_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (client : c.role = .client) :
    Http3Engine.Step c (controlSent c n 2) (.allocate .bidi) (clientAllocated c n) := by
  refine Or.inl ⟨rfl, by simp [Http3Engine.InputReady, (quiet_sent c n 2).restart], _, _,
    .core _ (.allocate _ _ ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ⟨client, ?_, ?_⟩⟩), Or.inl rfl,
    (close_quiet (allocated_facts c n).2.2.2).symm⟩ <;>
    simp [controlSent, controlOpened, Http3Engine.initial, Http3Engine.applicationPending,
      Http3Engine.availableStream, Http3Stream.counterBound]

theorem alloc_unique (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    ∀ a', Http3Engine.Step c (controlSent c n 2) (.allocate .bidi) a' → a' = clientAllocated c n := by
  apply step_unique
  · intro m hm; cases hm; rfl
  · apply plain_of
    intro out hout
    rw [(allocated_facts c n).1] at hout
    simp only [List.mem_singleton] at hout
    subst hout; trivial
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · exact (allocated_facts c n).2.2.2

theorem allocated_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (clientAllocated c n) := by
  obtain ⟨_, items, charge, _⟩ := allocated_facts c n
  obtain ⟨_, _, _, lo, li⟩ := floor
  simp only [Output.openCharge] at lo li
  refine ⟨by omega, ?_, ?_, ?_, by omega, ?_⟩ <;>
    simp [clientAllocated, Http3Engine.allocate, Http3Engine.emit, Http3Engine.applicationRequest,
      controlSent, controlOpened, Http3Engine.initial, Output.mandatoryCharge, Output.Mandatory,
      Admission.charge, Output.deferred, Http3Engine.outstandingStorage]

theorem both_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated)
    (decoder : ¬ Http3Engine.DecoderRequired c) :
    Http3Engine.Step c (clientAllocated c n) (.allocate .uni) (clientBoth c n) := by
  refine Or.inl ⟨(allocated_facts c n).2.2.2, ?_, _, _,
    .core _ (.allocate _ _ ⟨?_, ?_, ?_, ?_, fun _ => ⟨?_, fun d => absurd d decoder⟩, fun h => absurd h (by decide)⟩),
    Or.inl rfl, (close_quiet (both_facts c n).2.2).symm⟩ <;>
    simp [Http3Engine.InputReady, clientAllocated, Http3Engine.allocate, Http3Engine.emit,
      Http3Engine.applicationRequest, controlSent, controlOpened, Http3Engine.initial,
      Http3Engine.applicationPending, Http3Engine.availableStream, Http3Stream.counterBound]

theorem both_unique (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    ∀ a', Http3Engine.Step c (clientAllocated c n) (.allocate .uni) a' → a' = clientBoth c n := by
  apply step_unique
  · intro m hm; cases hm; rfl
  · apply plain_of
    intro out hout
    cases out <;> simp_all [Plain, clientBoth, clientAllocated, Http3Engine.allocate, Http3Engine.emit,
      controlSent, controlOpened, Http3Engine.initial]
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · exact (both_facts c n).2.2

theorem decoder_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated) :
    Http3Engine.Step c (clientAllocated c n) (.openQpack .decoder) (clientDecoder c n) := by
  refine Or.inl ⟨(allocated_facts c n).2.2.2, ?_, _, _,
    .core _ (.openQpack _ _ ⟨by decide, ?_, ?_, ?_, ?_⟩), Or.inl rfl,
    (close_quiet (decoder_facts c n).2.2.2).symm⟩ <;>
    simp [Http3Engine.InputReady, clientAllocated, Http3Engine.allocate, Http3Engine.emit,
      Http3Engine.applicationRequest, controlSent, controlOpened, Http3Engine.initial,
      Http3Engine.missingCritical]

theorem decoder_unique (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    ∀ a', Http3Engine.Step c (clientAllocated c n) (.openQpack .decoder) a' → a' = clientDecoder c n := by
  apply step_unique
  · intro m hm; cases hm; rfl
  · apply plain_of
    intro out hout
    cases out <;> simp_all [Plain, clientDecoder, clientAllocated, Http3Engine.requestCritical,
      Http3Engine.allocate, Http3Engine.emit, controlSent, controlOpened, Http3Engine.initial]
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · exact (decoder_facts c n).2.2.2

theorem decoder_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (clientDecoder c n) := by
  obtain ⟨items, charge, mand, _⟩ := decoder_facts c n
  obtain ⟨fm, _, _, lo, li⟩ := floor
  simp only [Output.openCharge, Output.startupCharge] at fm lo li
  have hd : Output.deferred (clientDecoder c n) = 0 := by
    simp [Output.deferred, clientDecoder, clientAllocated, Http3Engine.requestCritical,
      Http3Engine.allocate, Http3Engine.emit, controlSent, controlOpened, Http3Engine.initial]
  refine ⟨by omega, by omega, ?_, ?_, by omega, ?_⟩ <;>
    simp [clientDecoder, clientAllocated, Http3Engine.requestCritical, Http3Engine.allocate,
      Http3Engine.emit, controlSent, controlOpened, Http3Engine.initial, Http3Engine.outstandingStorage]

/-- The client allocates a request stream, the second allocation is
refused as `Busy` for want of an application slot (with the engine
unchanged), and the mandatory decoder stream open is then taken. -/
theorem slots_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (client : c.role = .client) (decoder : ¬ Http3Engine.DecoderRequired c)
    (slot : (capacity cfg).lowerItems < 2)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s4 s5 s6, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
        .Drain 2#u64 0#u64] s4 ∧ Rel c s4 (controlSent c n 2) ∧
      Http3.handle s4 (.Allocate .Bidi) = ok (.Ok (), s5) ∧ Rel c s5 (clientAllocated c n) ∧
      Http3.handle s5 (.Allocate .Uni) = ok (.Err .Busy, s5) ∧
      Http3Engine.Step c (clientAllocated c n) (.allocate .uni) (clientBoth c n) ∧
      Http3.handle s5 (.OpenQpack .Decoder) = ok (.Ok (), s6) ∧ Rel c s6 (clientDecoder c n) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0, .allocate .bidi,
          .openQpack .decoder] (clientDecoder c n) := by
  obtain ⟨_, s4, _, _, _, t4, cfg4, rel4, run4⟩ := control_run hc n setup attempted accepted remembered s
    started 2#u64 (by simp [client]) (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
  obtain ⟨s5, h5, rel5⟩ := take rel4 (ev := .Allocate .Bidi) rfl (alloc_step n client) (alloc_unique c n)
    (allocated_bounded n)
  have cfg5 : s5.config = cfg := (handle_config rel4 (ev := .Allocate .Bidi) rfl h5).trans cfg4
  have busy := refused_of_steps rel5 (ev := .Allocate .Uni) (e := .allocate .uni) rfl
    ⟨_, both_step n decoder⟩ (fun a' st => by
      rw [both_unique c n a' st, cfg5]
      intro b
      have items := b.2.2.2.2.1
      rw [(both_facts c n).1] at items
      omega)
  have hw : Output.world (.allocate .uni) = true := rfl
  simp only [hw, ↓reduceIte] at busy
  obtain ⟨s6, h6, rel6⟩ := take rel5 (ev := .OpenQpack .Decoder) rfl (decoder_step n) (decoder_unique c n)
    (decoder_bounded n)
  exact ⟨s4, s5, s6, t4, rel4, h5, rel5, busy, both_step n decoder, h6, rel6,
    run_append run4 (.cons _ _ _ _ _ (alloc_step n client) (.cons _ _ _ _ _ (decoder_step n) (.nil _)))⟩

/-! ## Notification slots -/

/-- The client with its control stream open and `k` fallback notices
queued. -/
def notices (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (k : Nat) : Http3Engine.Connection :=
  { controlSent c n 2 with upper := List.replicate k .fallback }

theorem notices_zero (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    notices c n 0 = controlSent c n 2 := rfl

theorem notices_emit (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (k : Nat) :
    Http3Engine.emit (notices c n k) [] [.fallback] = notices c n (k + 1) := by
  have none : ∀ s, Http3Engine.acceptedIdentifier s .fallback = none := fun _ => rfl
  simp [notices, Http3Engine.emit, Http3Engine.acceptedFloor, List.filterMap_cons, none,
    List.replicate_succ', controlSent, controlOpened, Http3Engine.initial]

theorem notices_step (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (k : Nat) :
    Http3Engine.Step c (notices c n k) .serviceUnavailable (notices c n (k + 1)) := by
  refine Or.inl ⟨rfl, by simp [Http3Engine.InputReady, notices, controlSent, controlOpened, Http3Engine.initial],
    _, _, .core _ (.fallback _), Or.inl rfl, ?_⟩
  rw [notices_emit]
  exact (close_quiet rfl).symm

theorem notices_unique (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (k : Nat) :
    ∀ a', Http3Engine.Step c (notices c n k) .serviceUnavailable a' → a' = notices c n (k + 1) := by
  apply step_unique
  · intro m hm; cases hm; exact notices_emit c n k
  · apply plain_of
    intro out hout
    simp [notices, controlSent, controlOpened] at hout
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · rfl

theorem notices_charge (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (k : Nat) :
    ((notices c n k).upper.map Output.upper).sum = k ∧ (notices c n k).upper.length = k := by
  simp [notices, Output.upper]

theorem notices_bounded (c : Http3Engine.Config) (n : Http3Engine.Negotiated) {k : Nat} {cap : Output.Capacity}
    (charge : k ≤ cap.upper) (items : k ≤ cap.upperItems) : Output.Bounded cap (notices c n k) := by
  obtain ⟨hc, hl⟩ := notices_charge c n k
  refine ⟨?_, ?_, by omega, ?_, ?_, by omega⟩ <;>
    simp [notices, controlSent, controlOpened, Http3Engine.initial, Output.applicationCharge,
      Output.mandatoryCharge, Admission.charge, Output.deferred, Http3Engine.outstandingStorage,
      Output.applicationItems]

/-- From the client with its control stream open, `handle` takes `k`
`serviceUnavailable` events while the notification slots and charge hold
`k` notices. -/
theorem notices_takes {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (n : Http3Engine.Negotiated)
    {s : Engine ROWS LOWER UPPER} (h0 : Rel c s (controlSent c n 2)) (cfg0 : s.config = cfg) :
    ∀ k, k ≤ (capacity cfg).upper → k ≤ (capacity cfg).upperItems →
      ∃ s', Takes s (List.replicate k .ServiceUnavailable) s' ∧ s'.config = cfg ∧ Rel c s' (notices c n k) ∧
        Http3Engine.Run c (controlSent c n 2) (List.replicate k .serviceUnavailable) (notices c n k)
  | 0, _, _ => ⟨s, .nil _, cfg0, by rw [notices_zero]; exact h0, .nil _⟩
  | k + 1, charge, items => by
    obtain ⟨s', t, cfg', rel, run⟩ := notices_takes n h0 cfg0 k (by omega) (by omega)
    obtain ⟨s'', h, rel'⟩ := take rel (ev := .ServiceUnavailable) rfl (notices_step c n k) (notices_unique c n k)
      (fun _ => by rw [cfg']; exact notices_bounded c n charge items)
    refine ⟨s'', ?_, (handle_config rel (ev := .ServiceUnavailable) rfl h).trans cfg', rel', ?_⟩
    · rw [List.replicate_succ']; exact takes_append t (.cons _ _ _ _ _ h (.nil _))
    · rw [List.replicate_succ']; exact run_append run (.cons _ _ _ _ _ (notices_step c n k) (.nil _))

/-- The client fills every notification slot with `serviceUnavailable`
notices; with charge left, the next one is refused (`Pending`: a provider
event) with the engine unchanged. -/
theorem notices_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered) (client : c.role = .client)
    (left : (capacity cfg).upperItems < (capacity cfg).upper)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s4 s', Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
        .Drain 2#u64 0#u64] s4 ∧
      Takes s4 (List.replicate (capacity cfg).upperItems .ServiceUnavailable) s' ∧
      Rel c s' (notices c n (capacity cfg).upperItems) ∧
      Http3.handle s' .ServiceUnavailable = ok (.Err .Pending, s') ∧
      Http3Engine.Step c (notices c n (capacity cfg).upperItems) .serviceUnavailable
        (notices c n ((capacity cfg).upperItems + 1)) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        ([.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0] ++
          List.replicate (capacity cfg).upperItems .serviceUnavailable)
        (notices c n (capacity cfg).upperItems) := by
  obtain ⟨_, s4, _, _, _, t4, cfg4, rel4, run4⟩ := control_run hc n setup attempted accepted remembered s
    started 2#u64 (by simp [client]) (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
  obtain ⟨s', t, cfg', rel, run⟩ := notices_takes n rel4 cfg4 (capacity cfg).upperItems (by omega) le_rfl
  have refused := refused_of_steps rel (ev := .ServiceUnavailable) (e := .serviceUnavailable) rfl
    ⟨_, notices_step c n _⟩ (fun a' st => by
      rw [notices_unique c n _ a' st, cfg']
      intro b
      have items := b.2.2.2.2.2
      rw [(notices_charge c n _).2] at items
      omega)
  have hw : Output.world .serviceUnavailable = false := rfl
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at refused
  exact ⟨s4, s', t4, t, rel, refused, notices_step c n _, run_append run4 run⟩

/-! ## The supported example client -/


/-- On the supported example client (2 application units in 1 slot): the
allocation is taken, and its spec state queues one `requestOpen`; the
second allocation's successor fits the application charge but not the one
slot, and `handle` refuses it as `Busy` with the engine unchanged; the
mandatory decoder open is taken after it. -/
theorem example_slots_run : ∃ (s s4 s5 s6 : Engine 1030#usize 12#usize 16#usize),
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
      .Drain 2#u64 0#u64] s4 ∧
    Http3.handle s4 (.Allocate .Bidi) = ok (.Ok (), s5) ∧
    Rel Http3Engine.Examples.config s5 (clientAllocated Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    (∃ r, (clientAllocated Http3Engine.Examples.config Http3Engine.Examples.negotiated).lower = [.requestOpen r]) ∧
    Output.applicationItems (clientAllocated Http3Engine.Examples.config Http3Engine.Examples.negotiated).lower = 1 ∧
    Http3.handle s5 (.Allocate .Uni) = ok (.Err .Busy, s5) ∧
    Output.applicationCharge (clientBoth Http3Engine.Examples.config Http3Engine.Examples.negotiated).lower ≤
      (capacity exampleConfig).lower ∧
    (capacity exampleConfig).lowerItems <
      Output.applicationItems (clientBoth Http3Engine.Examples.config Http3Engine.Examples.negotiated).lower ∧
    Http3.handle s5 (.OpenQpack .Decoder) = ok (.Ok (), s6) ∧
    Rel Http3Engine.Examples.config s6 (clientDecoder Http3Engine.Examples.config Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_new
  obtain ⟨s4, s5, s6, t4, _, h5, rel5, busy, _, h6, rel6, _⟩ := slots_run exampleConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl
    (by simp [Http3Engine.DecoderRequired, Http3Engine.Examples.config, Http3Engine.settingsValues])
    (by simp [capacity, exampleConfig]) s hs
  obtain ⟨hl, hi, _, _⟩ := allocated_facts Http3Engine.Examples.config Http3Engine.Examples.negotiated
  obtain ⟨bi, bc, _⟩ := both_facts Http3Engine.Examples.config Http3Engine.Examples.negotiated
  exact ⟨s, s4, s5, s6, hs, t4, h5, rel5, ⟨_, hl⟩, hi, busy, by rw [bc]; simp [capacity, exampleConfig],
    by rw [bi]; simp [capacity, exampleConfig], h6, rel6⟩

/-- On the supported example client (16386 units of notification charge in
16 slots): sixteen notices are taken, and the seventeenth, whose charge
fits, is refused for its slot with the engine unchanged. -/
theorem example_notices_run : ∃ (s s4 s' : Engine 1030#usize 12#usize 16#usize),
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
      .Drain 2#u64 0#u64] s4 ∧
    Takes s4 (List.replicate 16 .ServiceUnavailable) s' ∧
    Rel Http3Engine.Examples.config s' (notices Http3Engine.Examples.config Http3Engine.Examples.negotiated 16) ∧
    Http3.handle s' .ServiceUnavailable = ok (.Err .Pending, s') ∧
    17 ≤ (capacity exampleConfig).upper ∧ (capacity exampleConfig).upperItems = 16 := by
  obtain ⟨s, hs⟩ := example_new
  obtain ⟨s4, s', t4, t, rel, refused, _, _⟩ := notices_run exampleConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl
    (by simp [capacity, exampleConfig]) s hs
  have h16 : (capacity exampleConfig).upperItems = 16 := by simp [capacity, exampleConfig]
  rw [h16] at t rel
  exact ⟨s, s4, s', hs, t4, t, rel, refused, by simp [capacity, exampleConfig], h16⟩

#print axioms refused_of_steps
#print axioms handle_config
#print axioms slots_run
#print axioms notices_run
#print axioms example_slots_run
#print axioms example_notices_run

end Http3EngineRefines
