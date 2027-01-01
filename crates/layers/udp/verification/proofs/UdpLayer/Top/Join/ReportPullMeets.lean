import UdpLayer.Top.Join.ReportPullForm

/-! The addressed UDP pull uses the existing UDP refinement after
projecting its interface marker and answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

abbrev UdpBaseLog := List (Udp.Host.ResolutionEvent Msg)

def UdpPullRel {S : Type} (facts : Udp.Host.Facts)
    (Rel : S → UdpBaseLog → List UdpBaseHistoryItem → Prop)
    (state : S) (log : List UdpPullEvent) (history : List UdpPullHistoryItem) : Prop :=
  Kept (udpPullForm facts) udpPullReading log history ∧
    Rel state (udpPullLog log) (projectUdpHistory history)

local notation "BaseForm" => Udp.Host.formWithResolution Msg

theorem udp_pull_initial {S : Type} {facts : Udp.Host.Facts}
    {Rel : S → UdpBaseLog → List UdpBaseHistoryItem → Prop} {state : S}
    (initial : Rel state [] [])
    (kept : Kept (BaseForm facts) Udp.Host.udpResolutionReading [] []) :
    UdpPullRel facts Rel state [] [] :=
  ⟨⟨kept.allowed, rfl, rfl, .nil, .nil⟩, initial⟩

private theorem udpPull_latest (facts : Udp.Host.Facts) (log : List UdpPullEvent) :
    (udpPullForm facts).latest log = 0 := by
  induction log with
  | nil => rfl
  | cons event rest ih =>
    change max 0 ((udpPullForm facts).latest rest) = 0
    rw [ih]
    rfl

private theorem base_latest (facts : Udp.Host.Facts) (log : UdpBaseLog) :
    (BaseForm facts).latest log = 0 := by
  induction log with
  | nil => rfl
  | cons event rest ih =>
    change max 0 ((BaseForm facts).latest rest) = 0
    rw [ih]
    rfl

private theorem udpPull_clock {facts : Udp.Host.Facts} (log : List UdpPullEvent) (now : U64) :
    (udpPullForm facts).clock log now = (BaseForm facts).clock (udpPullLog log) now := by
  simp only [Rfc.clock, udpPull_latest, base_latest]

private theorem udpPull_at {facts : Udp.Host.Facts} (time : Nat) (events : List UdpPullEvent) :
    (udpPullForm facts).At time events := by
  intro event _ t ht
  cases ht

private theorem udpPull_own_base {facts : Udp.Host.Facts} {event : Udp.Host.ResolutionEvent Msg} :
    (udpPullForm facts).Own (.base event) ↔ (BaseForm facts).Own event := by
  change (event.below = [] ∧ event.above.map (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call UdpAsk) = []) ↔
    (event.below = [] ∧ event.above = [])
  simp

private theorem udpPull_log_mem {event : Udp.Host.ResolutionEvent Msg} {events : List UdpPullEvent} :
    event ∈ udpPullLog events → .base event ∈ events := by
  intro member
  rcases List.mem_filterMap.mp member with ⟨e, he, hr⟩
  cases e with
  | base e =>
    simp only [Option.some.injEq] at hr
    simpa only [hr] using he
  | reportPull empty => cases hr

private theorem udpPull_recoverable {facts : Udp.Host.Facts} {log : List UdpPullEvent} {t : Nat} :
    (udpPullForm facts).Recoverable log t ↔ (BaseForm facts).Recoverable (udpPullLog log) t := by
  constructor
  · rintro ⟨ext, own, _, finished⟩
    refine ⟨udpPullLog ext, fun e he => udpPull_own_base.mp (own _ (udpPull_log_mem he)), ?_, ?_⟩
    · intro event _ time ht
      cases ht
    · change (BaseForm facts).Finished (udpPullLog (log ++ ext)) at finished
      simpa only [udpPullLog_append] using finished
  · rintro ⟨ext, own, _, finished⟩
    refine ⟨ext.map UdpPullEvent.base, ?_, ?_, ?_⟩
    · intro event he
      obtain ⟨e, inExt, rfl⟩ := List.mem_map.mp he
      exact udpPull_own_base.mpr (own e inExt)
    · intro event _ time ht
      cases ht
    · change (BaseForm facts).Finished (udpPullLog (log ++ ext.map UdpPullEvent.base))
      simpa only [udpPullLog_append, udpPullLog_map_base] using finished

private theorem udpPull_onTime {facts : Udp.Host.Facts} {log events : List UdpPullEvent}
    {baseEvents : UdpBaseLog} {time initial : Nat}
    (project : udpPullLog events = baseEvents)
    (onTime : OnTime (BaseForm facts) (udpPullLog log) baseEvents time initial) :
    OnTime (udpPullForm facts) log events time initial := by
  intro recover
  apply udpPull_recoverable.mpr
  rw [udpPullLog_append, project]
  exact onTime (udpPull_recoverable.mp recover)

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple mem

variable {api : Api (Udp X M P R AD) Qy An} {facts : Udp.Host.Facts}
variable {Rel : Udp X M P R AD → UdpBaseLog → List UdpBaseHistoryItem → Prop}
variable {bound : Nat} {back backUp sized sizedDown allowLowerWait arrivalEvidence}

private theorem udpPull_append_base
    (base : MeetsRfc UdpTakes api (BaseForm facts) Udp.Host.udpResolutionReading
      bound back backUp Rel sized sizedDown allowLowerWait arrivalEvidence)
    {state next : Udp X M P R AD} {log : List UdpPullEvent} {history : List UdpPullHistoryItem}
    {events : UdpBaseLog} {step : List UdpBaseHistoryItem}
    (before : UdpPullRel facts Rel state log history)
    (after : Rel next (udpPullLog log ++ events) (projectUdpHistory history ++ step)) :
    UdpPullRel facts Rel next (log ++ events.map .base) (history ++ step.map liftUdpHistory) := by
  refine ⟨kept_append_udp_base before.1 (base.kept before.2) (base.kept after), ?_⟩
  simpa only [udpPullLog_append, udpPullLog_map_base, projectUdpHistory_append, projectUdpHistory_lift] using after

private theorem udpPull_finish_base
    (base : MeetsRfc UdpTakes api (BaseForm facts) Udp.Host.udpResolutionReading
      bound back backUp Rel sized sizedDown allowLowerWait arrivalEvidence)
    {state next : Udp X M P R AD} {log : List UdpPullEvent} {history : List UdpPullHistoryItem}
    {events : UdpBaseLog} {step : List UdpBaseHistoryItem} {now : U64}
    (before : UdpPullRel facts Rel state log history)
    (after : Rel next (udpPullLog log ++ events) (projectUdpHistory history ++ step))
    (timed : OnTime (BaseForm facts) (udpPullLog log) events
      ((BaseForm facts).clock (udpPullLog log) now) ((BaseForm facts).clock (udpPullLog log) now)) :
    UdpPullRel facts Rel next (log ++ events.map .base) (history ++ step.map liftUdpHistory) ∧
      (udpPullForm facts).At ((udpPullForm facts).clock log now) (events.map .base) ∧
      OnTime (udpPullForm facts) log (events.map .base)
        ((udpPullForm facts).clock log now) ((udpPullForm facts).clock log now) := by
  refine ⟨udpPull_append_base base before after, udpPull_at _ _, ?_⟩
  rw [udpPull_clock]
  exact udpPull_onTime (udpPullLog_map_base events) timed

private theorem udpPull_answer_lift (a : layer.Arrival Ab Rf) :
    (answer a : List UdpBaseHistoryItem).map liftUdpHistory =
      (answer a : List UdpPullHistoryItem) := by
  cases a <;> rfl

private theorem udpPull_pulled_lift (p : layer.Pulled Ab) :
    (pulled p : List UdpBaseHistoryItem).map liftUdpHistory =
      (pulled p : List UdpPullHistoryItem) := by
  cases p <;> rfl

private theorem udpPull_evidence_map {B : Type} {evidence : Option (B → Prop)}
    {b : B} {P Q : Prop} (map : P → Q) :
    withArrivalEvidence evidence b P → withArrivalEvidence evidence b Q := by
  cases evidence with
  | none => exact map
  | some evidence => exact fun proof received => map (proof received)

private theorem udpPull_held
    (base : MeetsRfc UdpTakes api (BaseForm facts) Udp.Host.udpResolutionReading
      bound back backUp Rel sized sizedDown allowLowerWait arrivalEvidence)
    {state holding : Udp X M P R AD} {log : List UdpPullEvent} {history : List UdpPullHistoryItem}
    {b : Bl} {es : UdpBaseLog} {now : U64}
    (before : UdpPullRel facts Rel state log history)
    (held : HeldThen UdpTakes (BaseForm facts) backUp Rel holding
      (udpPullLog log ++ es) (projectUdpHistory history ++ [.below b]) now) :
    HeldThen UdpTakes (udpPullForm facts) backUp (UdpPullRel facts Rel) holding
      (log ++ es.map .base) (history ++ [.below b]) now := by
  have complete {next : Udp X M P R AD} {extra : UdpBaseLog} {step : List UdpBaseHistoryItem}
      (related : Rel next (udpPullLog log ++ es ++ extra) (projectUdpHistory history ++ [.below b] ++ step))
      (onTime : OnTime (BaseForm facts) (udpPullLog log ++ es) extra
        ((BaseForm facts).clock (udpPullLog log ++ es) now) ((BaseForm facts).clock (udpPullLog log ++ es) now)) :
      UdpPullRel facts Rel next (log ++ es.map .base ++ extra.map .base)
        (history ++ [.below b] ++ step.map liftUdpHistory) ∧
      (udpPullForm facts).At ((udpPullForm facts).clock (log ++ es.map .base) now) (extra.map .base) ∧
      OnTime (udpPullForm facts) (log ++ es.map .base) (extra.map .base)
        ((udpPullForm facts).clock (log ++ es.map .base) now)
        ((udpPullForm facts).clock (log ++ es.map .base) now) := by
    refine ⟨?_, udpPull_at _ _, ?_⟩
    · have after := udpPull_append_base base before (events := es ++ extra) (step := [.below b] ++ step)
        (by simpa only [List.append_assoc] using related)
      simpa only [List.map_append, List.map_cons, List.map_nil, liftUdpHistory_below, List.append_assoc] using after
    · rw [udpPull_clock]
      apply udpPull_onTime (udpPullLog_map_base extra)
      simpa only [udpPullLog_append, udpPullLog_map_base] using onTime
  constructor
  · obtain ⟨next, extra, run, rel, _, onTime⟩ := held.drop
    exact ⟨next, extra.map .base, run, complete rel onTime⟩
  · obtain ⟨o, read, deliver⟩ := held.held
    refine ⟨o, read, fun x found => ?_⟩
    obtain ⟨⟨next, extra, run, rel, _, onTime⟩, refused⟩ := deliver x found
    refine ⟨⟨next, extra.map .base, run, complete rel onTime⟩, fun why holds => ?_⟩
    obtain ⟨key, hkey, next, extra, run, rel, _, onTime⟩ := refused why holds
    exact ⟨key, hkey, next, extra.map .base, run, complete rel onTime⟩

/-- Addressing the UDP report drain preserves the whole UDP RFC
refinement, including its ordinary calls, progress, and arrival evidence. -/
theorem udp_meets_rfc_with_report_pull
    (base : MeetsRfc UdpTakes api (BaseForm facts) Udp.Host.udpResolutionReading
      bound back backUp Rel sized sizedDown allowLowerWait arrivalEvidence) :
    MeetsRfc UdpTakes (udpApiWithPull mem api) (udpPullForm facts) udpPullReading
      bound back backUp (UdpPullRel facts Rel) sized sizedDown allowLowerWait arrivalEvidence := by
  refine
    { kept := fun related => related.1
      arrive := ?_
      call := ?_
      pull := ?_
      header := fun rq _ => nomatch rq
      want := fun _ rq _ => nomatch rq
      prepare := ?_
      unblocked := ?_
      wake := ?_
      progress := ?_ }
  · intro s log h now b before
    apply udpPull_evidence_map (b := b) _ (base.arrive now b before.2)
    rintro ⟨a, s', run, hands, arrival⟩
    refine ⟨a, s', run, hands, Or.inl ?_⟩
    rcases arrival with
      ⟨es, after, _, onTime, held, refused⟩ | ⟨_, _, control, _⟩
    · refine ⟨es.map .base, fun hn => ?_, udpPull_at _ _, ?_, fun isHeld => ?_,
        fun x isUp why holds => ?_⟩
      · simpa only [List.map_cons, liftUdpHistory_below, udpPull_answer_lift] using
          udpPull_append_base base before (after hn)
      · rw [udpPull_clock]
        exact udpPull_onTime (udpPullLog_map_base es) onTime
      · exact udpPull_held base before (held isHeld)
      · subst a
        obtain ⟨s'', es', run', after', _, onTime'⟩ := refused x rfl why holds
        have lifted : UdpPullRel facts Rel s' (log ++ es.map .base)
            (h ++ [.below b, .up (.record x)]) := by
          exact udpPull_append_base base before (step := [.below b, .up (.record x)])
            (after (by intro impossible; cases impossible))
        have after'' : Rel s'' (udpPullLog (log ++ es.map .base) ++ es')
            (projectUdpHistory (h ++ [.below b, .up (.record x)]) ++ [.above (.refusal why)]) := by
          have projected : projectUdpHistory ([.below b, .up (.record x)] : List UdpPullHistoryItem) =
              ([.below b, .up (.record x)] : List UdpBaseHistoryItem) := rfl
          simpa only [udpPullLog_append, udpPullLog_map_base, projectUdpHistory_append, projected,
            List.append_assoc, answer] using after'
        refine ⟨s'', es'.map .base, run', ?_⟩
        have timed : OnTime (BaseForm facts) (udpPullLog (log ++ es.map .base)) es'
            ((BaseForm facts).clock (udpPullLog (log ++ es.map .base)) now)
            ((BaseForm facts).clock (udpPullLog (log ++ es.map .base)) now) := by
          simpa only [udpPullLog_append, udpPullLog_map_base] using onTime'
        exact udpPull_finish_base base lifted after'' timed
    · exact (False.elim control : _)
  · intro s log h now request admitted before
    cases request with
    | inl q =>
      obtain ⟨answer, next, es, run, after, _, onTime⟩ := base.call now q admitted before.2
      refine ⟨.inl answer, next, es.map .base, ?_, udpPull_finish_base base before after onTime⟩
      change (do
        let (x, next) ← api.call s now q
        ok (Sum.inl x, next)) = ok (.inl answer, next)
      rw [run, bind_ok]
      rfl
    | inr marker =>
      obtain rfl : marker = .report := admitted
      obtain ⟨report, next, es, run, after, _, onTime, _⟩ := base.pull now before.2
      obtain ⟨below, above, made, down⟩ := Kept.step (base.kept before.2) (base.kept after)
      have kept := kept_append_udp_addressed_pull before.1 (base.kept after).allowed
        (by cases report <;> exact below) (by cases report <;> exact above) made
        (List.length_eq_zero_iff.mp (down.length_eq.symm.trans (by cases report <;> rfl)))
      refine ⟨.inr (.pulled report), next, udpAddressedPullEvents report es, ?_, ⟨kept, ?_⟩, udpPull_at _ _, ?_⟩
      · change (do
          let (x, next) ← (UdpTakes).pull s now
          ok (Sum.inr (UdpAskAnswer.pulled x), next)) = ok (.inr (.pulled report), next)
        rw [run, bind_ok]
        rfl
      · simpa only [udpPullLog_append, udpPullLog_addressed_pull, projectUdpHistory_append,
          projectUdpHistory_pull_call] using after
      · rw [udpPull_clock]
        exact udpPull_onTime (udpPullLog_addressed_pull report es) onTime
  · intro s log h now before
    obtain ⟨p, s', es, run, after, _, onTime, refused⟩ := base.pull now before.2
    have mid : UdpPullRel facts Rel s' (log ++ es.map .base) (h ++ pulled p) := by
      simpa only [udpPull_pulled_lift] using udpPull_append_base base before after
    refine ⟨p, s', es.map .base, run, mid, udpPull_at _ _, ?_, fun x isUp why holds => ?_⟩
    · rw [udpPull_clock]
      exact udpPull_onTime (udpPullLog_map_base es) onTime
    · subst p
      obtain ⟨s'', es', run', after', _, onTime'⟩ := refused x rfl why holds
      have after'' : Rel s'' (udpPullLog (log ++ es.map .base) ++ es')
          (projectUdpHistory (h ++ pulled (.Up x)) ++ [.above (.refusal why)]) := by
        have projected : projectUdpHistory ([.up (.record x)] : List UdpPullHistoryItem) =
            ([.up (.record x)] : List UdpBaseHistoryItem) := rfl
        rw [udpPullLog_append, udpPullLog_map_base, projectUdpHistory_append]
        change Rel s'' (udpPullLog log ++ es ++ es')
          (projectUdpHistory h ++ projectUdpHistory [.up (.record x)] ++ [.above (.refusal why)])
        rw [projected]
        simpa only [List.append_assoc, List.singleton_append] using after'
      have timed : OnTime (BaseForm facts) (udpPullLog (log ++ es.map .base)) es'
          ((BaseForm facts).clock (udpPullLog (log ++ es.map .base)) now)
          ((BaseForm facts).clock (udpPullLog (log ++ es.map .base)) now) := by
        simpa only [udpPullLog_append, udpPullLog_map_base] using onTime'
      refine ⟨s'', es'.map .base, run', ?_⟩
      have successorHistory :
          h ++ pulled (.Up x) ++ ([.above (.refusal why)] : List UdpBaseHistoryItem).map liftUdpHistory =
            h ++ [.up (.record x), .above (.refusal why)] := by
        rw [List.append_assoc]
        rfl
      rw [← successorHistory]
      exact udpPull_finish_base base mid after'' timed
  · intro s log h now before
    obtain ⟨o, prepared, es, run, after, _, active, quiet⟩ := base.prepare now before.2
    have mid : UdpPullRel facts Rel prepared (log ++ es.map .base) h := by
      have h0 := udpPull_append_base base before (step := []) (by simpa only [List.append_nil] using after)
      simpa only [List.map_nil, List.append_nil] using h0
    refine ⟨o, prepared, es.map .base, run, mid, udpPull_at _ _, ?_, ?_⟩
    · intro hd found
      obtain ⟨bounded, size, onTime, emit, unsent, deferred⟩ := active hd found
      refine ⟨bounded, size, ?_, ?_, ?_, ?_⟩
      · rw [udpPull_clock]
        exact udpPull_onTime (udpPullLog_map_base es) onTime
      · intro out length
        obtain ⟨s'', out', es', run', length', after', _, onTime'⟩ := emit out length
        refine ⟨s'', out', es'.map .base, run', length', udpPull_finish_base base mid (step := [.down (.unit hd.requested out'.val)]) ?_ ?_⟩
        · simpa only [udpPullLog_append, udpPullLog_map_base] using after'
        · simpa only [udpPullLog_append, udpPullLog_map_base] using onTime'
      · intro f
        obtain ⟨s'', es', run', after', _, onTime'⟩ := unsent f
        refine ⟨s'', es'.map .base, run', udpPull_finish_base base mid (step := [.down (.request hd.requested), .unsent f]) ?_ ?_⟩
        · simpa only [udpPullLog_append, udpPullLog_map_base] using after'
        · simpa only [udpPullLog_append, udpPullLog_map_base] using onTime'
      · obtain ⟨s'', es', run', ⟨after', _⟩, _, onTime'⟩ := deferred
        have endStep := udpPull_finish_base base mid
          (events := es') (step := [.deferred (callTime now)])
          (by simpa only [udpPullLog_append, udpPullLog_map_base] using after')
          (by simpa only [udpPullLog_append, udpPullLog_map_base] using onTime')
        refine ⟨s'', es'.map .base, run', DeferredThen.plain (fun _ notDefers => notDefers) endStep.1,
          endStep.2⟩
    · intro empty
      obtain ⟨onTime, noReport⟩ := quiet empty
      refine ⟨?_, fun no => ?_⟩
      · rw [udpPull_clock]
        exact udpPull_onTime (udpPullLog_map_base es) onTime
      · obtain ⟨_, finished⟩ := noReport no
        refine ⟨fun _ _ _ due => due, fun w hw wmax recover => ?_⟩
        rw [udpPull_latest, udpPull_recoverable, udpPullLog_append, udpPullLog_map_base] at recover
        change QuietEnd allowLowerWait UdpTakes prepared
          ((BaseForm facts).Finished (udpPullLog (log ++ es.map .base)))
        rw [udpPullLog_append, udpPullLog_map_base]
        exact finished w hw wmax (by simpa only [base_latest] using recover)
  · intro s log h before
    obtain ⟨s', run, after⟩ := base.unblocked before.2
    exact ⟨s', run, before.1, after⟩
  · intro s log h before
    obtain ⟨w, run, onTime⟩ := base.wake before.2
    refine ⟨w, run, fun recover t missed => ?_⟩
    rw [udpPull_latest, udpPull_recoverable] at recover
    exact onTime (by simpa only [base_latest] using recover) t
      (fun recovers => missed (udpPull_recoverable.mpr recovers))
  · obtain ⟨rank, burst, taken, empty, prepare, poll, emit, unsent⟩ := base.progress
    refine ⟨rank, burst, fun now s' rel => taken now s' rel.2,
      fun now s' rel => empty now s' rel.2,
      fun now s' rel => prepare now s' rel.2, ?_,
      fun now hd s' out s'' out' rel => emit now hd s' out s'' out' rel.2,
      fun now hd s' f s'' rel => unsent now hd s' f s'' rel.2⟩
    intro s log h now s' s'' w rel hp hpull hw hne hlt
    rw [udpPull_clock] at hlt ⊢
    exact poll now s' s'' w rel.2 hp hpull hw hne hlt

#print axioms udp_meets_rfc_with_report_pull

end UdpLayerTop
