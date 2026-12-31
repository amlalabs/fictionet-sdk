import UdpLayer.Inv.CrossedAs
import UdpLayer.Top.Form.Pull
import UdpLayer.Top.Join.ReportPullReadback

/-! The addressed report operation adds an interface request. Its UDP
projection still uses the existing delivery and refill events. -/

open Aeneas Aeneas.Std Result fictionet_core UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

def liftUdpHistory : UdpBaseHistoryItem → UdpPullHistoryItem := crossedAs Sum.inl Sum.inl

theorem liftUdpHistory_below (record : Bl) : liftUdpHistory (.below record) = .below record := rfl

@[simp] theorem projectUdpHistory_append (old new : List UdpPullHistoryItem) :
    projectUdpHistory (old ++ new) = projectUdpHistory old ++ projectUdpHistory new := List.filterMap_append

theorem project_lift_told (value : Told Ab An Nr) :
    projectUdpTold (toldAs Sum.inl value) = some value := by cases value <;> rfl

private theorem project_lift_history_item (item : UdpBaseHistoryItem) :
    projectUdpHistoryItem (liftUdpHistory item) = some item := by
  cases item <;> try rfl
  · simp [liftUdpHistory, crossedAs, projectUdpHistoryItem, project_lift_told]
  · rename_i asked; cases asked <;> rfl
  · simp [liftUdpHistory, crossedAs, projectUdpHistoryItem, project_lift_told]

@[simp] theorem projectUdpHistory_lift (history : List UdpBaseHistoryItem) :
    projectUdpHistory (history.map liftUdpHistory) = history := by
  induction history <;> simp_all [projectUdpHistory, project_lift_history_item]

@[simp] theorem projectUdpHistory_pull_call (report : layer.Pulled Ab) :
    projectUdpHistory [.above (.call (.inr .report)), .up (.answer (.inr (.pulled report)))] =
      (pulled report : List UdpBaseHistoryItem) := by cases report <;> rfl

/-- A report request is recorded in the addressed interface. A nonempty
answer reads the original UDP report event; an empty answer uses the
request marker itself. -/
def udpAddressedPullEvents (report : layer.Pulled Ab) (events : List (Udp.Host.ResolutionEvent Msg)) :
    List UdpPullEvent :=
  let empty := match report with
    | .Nothing => some false
    | .Taken => some true
    | .Up _ => none
  .reportPull empty :: events.map .base

@[simp] theorem udpPullLog_addressed_pull (report : layer.Pulled Ab)
    (events : List (Udp.Host.ResolutionEvent Msg)) :
    udpPullLog (udpAddressedPullEvents report events) = events := by
  change udpPullLog (events.map UdpPullEvent.base) = events
  exact udpPullLog_map_base events

private theorem flatMap_map_udp {A B C : Type} (events : List A) (read : A → List B) (put : B → C) :
    events.flatMap (fun e => (read e).map put) = (events.flatMap read).map put := by
  induction events <;> simp_all

/-- The addressed UDP answer extends the read-back history using the exact
existing UDP pull events and the one request marker. -/
theorem kept_append_udp_addressed_pull
    {facts : Udp.Host.Facts} {log : List UdpPullEvent} {history : List UdpPullHistoryItem}
    {report : layer.Pulled Ab} {events : List (Udp.Host.ResolutionEvent Msg)}
    (before : Kept (udpPullForm facts) udpPullReading log history)
    (allowed : (Udp.Host.formWithResolution Msg facts).Allowed (udpPullLog log ++ events))
    (below : events.flatMap (Udp.Host.formWithResolution Msg facts).below = [])
    (above : events.flatMap (Udp.Host.formWithResolution Msg facts).above = [])
    (made : List.Forall₂ Udp.Host.udpResolutionReading.up (ups (pulled report : List UdpBaseHistoryItem))
      ((Udp.Host.formWithResolution Msg facts).madeUp events))
    (down : (Udp.Host.formWithResolution Msg facts).madeDown events = []) :
    Kept (udpPullForm facts) udpPullReading (log ++ udpAddressedPullEvents report events)
      (history ++ [.above (.call (.inr .report)), .up (.answer (.inr (.pulled report)))]) := by
  refine extend_kept before ?_ ?_ ?_ ?_ ?_
  · change (Udp.Host.formWithResolution Msg facts).Allowed (udpPullLog (log ++ _))
    simpa only [udpPullLog_append, udpPullLog_addressed_pull] using allowed
  · change events.flatMap Udp.Host.ResolutionEvent.below = [] at below
    simpa only [udpAddressedPullEvents, udpPullForm, tookBelow, List.flatMap_cons,
      List.flatMap_map, List.nil_append, Function.comp_apply] using below
  · simp only [udpAddressedPullEvents, List.flatMap_cons, List.flatMap_map,
      tookAbove, udpPullReading, List.nil_append, List.cons_append]
    change Sum.inr UdpAsk.report :: events.flatMap (fun event => event.above.map Sum.inl) = [Sum.inr UdpAsk.report]
    have projected : events.flatMap (fun event => event.above.map (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call UdpAsk)) =
        (events.flatMap Udp.Host.ResolutionEvent.above).map Sum.inl := by
      exact flatMap_map_udp events Udp.Host.ResolutionEvent.above Sum.inl
    rw [projected]
    change events.flatMap Udp.Host.ResolutionEvent.above = [] at above
    rw [above]
    rfl
  · change List.Forall₂ udpPullReading.up _ ((udpPullForm facts).madeUp _)
    let outputs := (Udp.Host.formWithResolution Msg facts).madeUp events
    have projected : events.flatMap (fun event =>
        event.up.map (Sum.inl : Udp.Host.Up Msg → Sum (Udp.Host.Up Msg) UdpSaid)) =
        outputs.map Sum.inl :=
      flatMap_map_udp events Udp.Host.ResolutionEvent.up Sum.inl
    change List.Forall₂ Udp.Host.udpResolutionReading.up (ups (pulled report : List UdpBaseHistoryItem))
      outputs at made
    have outputMap (empty : Option Bool) :
        (udpPullForm facts).madeUp (.reportPull empty :: events.map .base) =
          empty.toList.map (.inr ∘ .noReport) ++ outputs.map Sum.inl := by
      rw [Rfc.madeUp, List.flatMap_cons, List.flatMap_map]
      exact congrArg (fun tail => empty.toList.map (.inr ∘ .noReport) ++ tail) projected
    cases report with
    | Up report =>
      change List.Forall₂ Udp.Host.udpResolutionReading.up [.record report] outputs at made
      have hLen : outputs.length = 1 := made.length_eq.symm
      have ⟨output, hout⟩ : ∃ output, outputs = [output] := by
        cases h : outputs with
        | nil => simp [h] at hLen
        | cons output rest =>
          have hrest : rest = [] := List.length_eq_zero_iff.mp (by simpa [h] using hLen)
          exact ⟨output, by simp [hrest]⟩
      rw [hout] at made
      change List.Forall₂ udpPullReading.up [.answer (.inr (.pulled (.Up report)))]
        ((udpPullForm facts).madeUp (.reportPull none :: events.map .base))
      rw [outputMap none, hout]
      exact .cons (by cases made with | cons reads _ => exact reads) .nil
    | Nothing | Taken =>
      have hout : outputs = [] := List.forall₂_nil_left_iff.mp made
      simp only [udpAddressedPullEvents, outputMap, hout]
      exact .cons rfl .nil
  · change events.flatMap Udp.Host.ResolutionEvent.down = [] at down
    simp only [udpAddressedPullEvents, udpPullForm, List.flatMap_cons,
      List.flatMap_map, List.nil_append, downs, List.filterMap_cons, Ev.asDown,
      List.filterMap_nil]
    change List.Forall₂ udpPullReading.down [] (events.flatMap Udp.Host.ResolutionEvent.down)
    rw [down]
    exact .nil

/-- The original history is UDP's part of the enlarged one. -/
theorem projectUdpHistory_projects (history : List UdpPullHistoryItem) :
    Projects projectUdpTold (projectUdpHistory history) history where
  ups := by
    simp only [ups, projectUdpHistory, List.filterMap_filterMap]
    refine List.filterMap_congr fun item _ => ?_
    cases item with
    | up said | lost said => cases told : projectUdpTold said <;> simp [projectUdpHistoryItem, Ev.asUp, told]
    | above asked => cases asked with | call q => cases q <;> rfl | unit | request | refusal => rfl
    | _ => rfl
  downs := by
    simp only [downs, projectUdpHistory, List.filterMap_filterMap]
    refine List.filterMap_congr fun item _ => ?_
    cases item with
    | up said | lost said => cases told : projectUdpTold said <;> simp [projectUdpHistoryItem, Ev.asDown, told]
    | above asked => cases asked with | call q => cases q <;> rfl | unit | request | refusal => rfl
    | _ => rfl

/-- The enlarged reading reads UDP's own items as before. -/
theorem udpPullReading_reads : ReadsAs udpPullReading Sum.inl Sum.inl projectUdpTold where
  below := rfl
  above _ asked := by cases asked with | unit rq _ | request rq => cases rq | call | refusal => rfl
  up {said _} read := by cases said <;> exact read
  down := rfl
  released := rfl
  deferred := rfl
  failed := rfl
  waiting := rfl
  projects := project_lift_told

theorem udpPullForm_has {facts : Udp.Host.Facts} : HasEvents (udpPullForm facts) .base := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Ordinary UDP operations retain their original RFC events and port
interpretation even after an addressed retry pull. -/
theorem kept_append_udp_base
    {facts : Udp.Host.Facts} {log : List UdpPullEvent} {history : List UdpPullHistoryItem}
    {events : List (Udp.Host.ResolutionEvent Msg)} {step : List UdpBaseHistoryItem}
    (before : Kept (udpPullForm facts) udpPullReading log history)
    (baseBefore : Kept (Udp.Host.formWithResolution Msg facts) Udp.Host.udpResolutionReading
      (udpPullLog log) (projectUdpHistory history))
    (baseAfter : Kept (Udp.Host.formWithResolution Msg facts) Udp.Host.udpResolutionReading
      (udpPullLog log ++ events) (projectUdpHistory history ++ step)) :
    Kept (udpPullForm facts) udpPullReading (log ++ events.map .base) (history ++ step.map liftUdpHistory) := by
  obtain ⟨below, above, up, down⟩ := Kept.step baseBefore baseAfter
  refine kept_append_crossed udpPullReading_reads udpPullForm_has (projectUdpHistory_projects history) before ?_ below above up down
  change (Udp.Host.formWithResolution Msg facts).Allowed (udpPullLog (log ++ _))
  simpa only [udpPullLog_append, udpPullLog_map_base] using baseAfter.allowed

#print axioms kept_append_udp_addressed_pull
#print axioms kept_append_udp_base

end UdpLayerTop
