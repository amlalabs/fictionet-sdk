import UdpLayer.Top.Join.ReportPullReadback

/-! The addressed report operation adds an interface request. Its UDP
projection still uses the existing delivery and refill events. -/

open Aeneas Aeneas.Std Result fictionet_core UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

abbrev UdpBaseHistoryItem := Calls.Ev Bl Ab layer.NoUnit Ur Rd Rf Qy An Nr
abbrev UdpPullHistoryItem := Calls.Ev Bl Ab layer.NoUnit Ur Rd Rf UdpPullCall UdpPullAnswer Nr

inductive UdpPullEvent where
  | base (event : Udp.Host.ResolutionEvent Msg)
  | reportPull (empty : Option Bool)

/-- Forget the addressed request and keep the original UDP events. -/
def udpPullLog : List UdpPullEvent → List (Udp.Host.ResolutionEvent Msg) :=
  List.filterMap fun | .base event => some event | .reportPull _ => none

def udpPullForm (facts : Udp.Host.Facts) :
    Rfc UdpPullEvent (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
      (Sum (Udp.Host.Up Msg) Bool) (Sum Udp.Host.Call Unit) Udp.Host.ToIp where
  Allowed log := (Udp.Host.formWithResolution Msg facts).Allowed (udpPullLog log)
  Finished log := (Udp.Host.formWithResolution Msg facts).Finished (udpPullLog log)
  below
    | .base event => event.below
    | .reportPull _ => []
  above
    | .base event => event.above.map Sum.inl
    | .reportPull _ => [.inr ()]
  up
    | .base event => event.up.map Sum.inl
    | .reportPull empty => empty.toList.map Sum.inr
  down
    | .base event => event.down
    | .reportPull _ => []
  time _ := none

private def liftUdpTold : Told Ab An Nr → Told Ab UdpPullAnswer Nr
  | .record value => .record value
  | .answer value => .answer (.inl value)
  | .never reason => .never reason

private def projectUdpTold : Told Ab UdpPullAnswer Nr → Option (Told Ab An Nr)
  | .record value => some (.record value)
  | .answer (.inl value) => some (.answer value)
  | .answer (.inr (.Up value)) => some (.record value)
  | .answer (.inr .Taken) | .answer (.inr .Nothing) => none
  | .never reason => some (.never reason)

private def liftUdpAsked : Asked layer.NoUnit Ur Qy → Asked layer.NoUnit Ur UdpPullCall
  | .unit rq bytes => .unit rq bytes
  | .request rq => .request rq
  | .call value => .call (.inl value)
  | .refusal reason => .refusal reason

def liftUdpHistory : UdpBaseHistoryItem → UdpPullHistoryItem
  | .below value => .below value
  | .offered value => .offered value
  | .unsent reason => .unsent reason
  | .up value => .up (liftUdpTold value)
  | .above value => .above (liftUdpAsked value)
  | .down value => .down value
  | .deferred time => .deferred time
  | .lost value => .lost (liftUdpTold value)
  | .released => .released
  | .failedUp token => .failedUp token
  | .failed token => .failed token
  | .resolving token => .resolving token
  | .waiting token => .waiting token

private def projectUdpHistoryItem : UdpPullHistoryItem → Option UdpBaseHistoryItem
  | .below value => some (.below value)
  | .offered value => some (.offered value)
  | .unsent reason => some (.unsent reason)
  | .up value => (projectUdpTold value).map Calls.Ev.up
  | .above (.unit rq bytes) => some (.above (.unit rq bytes))
  | .above (.request rq) => some (.above (.request rq))
  | .above (.call (.inl value)) => some (.above (.call value))
  | .above (.call (.inr ())) => none
  | .above (.refusal reason) => some (.above (.refusal reason))
  | .down value => some (.down value)
  | .deferred time => some (.deferred time)
  | .lost value => (projectUdpTold value).map Calls.Ev.lost
  | .released => some .released
  | .failedUp token => some (.failedUp token)
  | .failed token => some (.failed token)
  | .resolving token => some (.resolving token)
  | .waiting token => some (.waiting token)

def projectUdpHistory (history : List UdpPullHistoryItem) : List UdpBaseHistoryItem :=
  history.filterMap projectUdpHistoryItem

def udpPullReading :
    Reading (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
      (Sum (Udp.Host.Up Msg) Bool) (Sum Udp.Host.Call Unit) Udp.Host.ToIp
      (Took Bl Nr) (Told Ab UdpPullAnswer Nr) (Asked layer.NoUnit Ur UdpPullCall) (Item Rd Rf) where
  below := Udp.Host.udpResolutionReading.below
  above past
    | .unit rq _ => nomatch rq
    | .request rq => nomatch rq
    | .call (.inl q) => .inl (Udp.Host.udpResolutionReading.above (past.filterMap projectUdpTold) (.call q))
    | .call (.inr ()) => .inr ()
    | .refusal reason => .inl (Udp.Host.udpResolutionReading.above (past.filterMap projectUdpTold) (.refusal reason))
  up
    | .answer (.inr .Nothing), .inr empty => empty = false
    | .answer (.inr .Taken), .inr empty => empty = true
    | value, .inl output =>
      match projectUdpTold value with
      | some report => Udp.Host.udpResolutionReading.up report output
      | none => False
    | _, _ => False
  down := Udp.Host.udpResolutionReading.down
  deferred := Udp.Host.udpResolutionReading.deferred
  failed := Udp.Host.udpResolutionReading.failed
  waiting := Udp.Host.udpResolutionReading.waiting

@[simp] theorem udpPullLog_append (log events : List UdpPullEvent) :
    udpPullLog (log ++ events) = udpPullLog log ++ udpPullLog events := List.filterMap_append

@[simp] theorem udpPullLog_map_base (events : List (Udp.Host.ResolutionEvent Msg)) :
    udpPullLog (events.map UdpPullEvent.base) = events := by
  induction events <;> simp_all [udpPullLog]

@[simp] theorem projectUdpHistory_append (old new : List UdpPullHistoryItem) :
    projectUdpHistory (old ++ new) = projectUdpHistory old ++ projectUdpHistory new := List.filterMap_append

private theorem project_lift_told (value : Told Ab An Nr) :
    projectUdpTold (liftUdpTold value) = some value := by cases value <;> rfl

private theorem project_lift_history_item (item : UdpBaseHistoryItem) :
    projectUdpHistoryItem (liftUdpHistory item) = some item := by
  cases item <;> try rfl
  · simp [liftUdpHistory, projectUdpHistoryItem, project_lift_told]
  · rename_i asked; cases asked <;> rfl
  · simp [liftUdpHistory, projectUdpHistoryItem, project_lift_told]

@[simp] theorem projectUdpHistory_lift (history : List UdpBaseHistoryItem) :
    projectUdpHistory (history.map liftUdpHistory) = history := by
  induction history <;> simp_all [projectUdpHistory, project_lift_history_item]

@[simp] theorem projectUdpHistory_pull_call (report : layer.Pulled Ab) :
    projectUdpHistory [.above (.call (.inr ())), .up (.answer (.inr report))] =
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

private theorem kept_append_read
    {facts : Udp.Host.Facts} {log events : List UdpPullEvent} {history step : List UdpPullHistoryItem}
    (before : Kept (udpPullForm facts) udpPullReading log history)
    (allowed : (udpPullForm facts).Allowed (log ++ events))
    (below : events.flatMap (udpPullForm facts).below = tookBelow udpPullReading history step)
    (above : events.flatMap (udpPullForm facts).above = tookAbove udpPullReading history step)
    (givenUp : List.Forall₂ udpPullReading.up (ups step) ((udpPullForm facts).madeUp events))
    (givenDown : List.Forall₂ udpPullReading.down (downs step) ((udpPullForm facts).madeDown events)) :
    Kept (udpPullForm facts) udpPullReading (log ++ events) (history ++ step) := by
  refine ⟨allowed, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, before.below, below]
    simpa only [List.nil_append] using (tookBelow_append (rd := udpPullReading) [] history step).symm
  · rw [List.flatMap_append, before.above, above]
    simpa only [List.nil_append] using (tookAbove_append (rd := udpPullReading) [] history step).symm
  · rw [Rfc.madeUp, List.flatMap_append, ups_append]
    exact forall₂_append before.up givenUp
  · rw [Rfc.madeDown, List.flatMap_append, downs_append]
    exact forall₂_append before.down givenDown

private theorem flatMap_map_udp {A B C : Type} (events : List A) (read : A → List B) (put : B → C) :
    events.flatMap (fun e => (read e).map put) = (events.flatMap read).map put := by
  induction events <;> simp_all

private theorem forall₂_map_udp {A B C D : Type} {read : A → B → Prop} {read' : C → D → Prop}
    {xs : List A} {ys : List B} (f : A → C) (g : B → D)
    (readOne : ∀ x y, read x y → read' (f x) (g y)) (items : List.Forall₂ read xs ys) :
    List.Forall₂ read' (xs.map f) (ys.map g) := by
  induction items with
  | nil => exact .nil
  | cons one _ ih => exact .cons (readOne _ _ one) ih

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
      (history ++ [.above (.call (.inr ())), .up (.answer (.inr report))]) := by
  apply kept_append_read before
  · change (Udp.Host.formWithResolution Msg facts).Allowed (udpPullLog (log ++ _))
    simpa only [udpPullLog_append, udpPullLog_addressed_pull] using allowed
  · change events.flatMap Udp.Host.ResolutionEvent.below = [] at below
    simpa only [udpAddressedPullEvents, udpPullForm, tookBelow, List.flatMap_cons,
      List.flatMap_map, List.nil_append, Function.comp_apply] using below
  · simp only [udpAddressedPullEvents, List.flatMap_cons, List.flatMap_map,
      tookAbove, udpPullReading, List.nil_append, List.cons_append]
    change Sum.inr () :: events.flatMap (fun event => event.above.map Sum.inl) = [Sum.inr ()]
    have projected : events.flatMap (fun event => event.above.map (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call Unit)) =
        (events.flatMap Udp.Host.ResolutionEvent.above).map Sum.inl := by
      exact flatMap_map_udp events Udp.Host.ResolutionEvent.above Sum.inl
    rw [projected]
    change events.flatMap Udp.Host.ResolutionEvent.above = [] at above
    rw [above]
    rfl
  · let outputs := (Udp.Host.formWithResolution Msg facts).madeUp events
    have projected : events.flatMap (fun event =>
        event.up.map (Sum.inl : Udp.Host.Up Msg → Sum (Udp.Host.Up Msg) Bool)) =
        outputs.map Sum.inl :=
      flatMap_map_udp events Udp.Host.ResolutionEvent.up Sum.inl
    change List.Forall₂ Udp.Host.udpResolutionReading.up (ups (pulled report : List UdpBaseHistoryItem))
      outputs at made
    have outputMap (empty : Option Bool) :
        (udpPullForm facts).madeUp (.reportPull empty :: events.map .base) =
          empty.toList.map Sum.inr ++ outputs.map Sum.inl := by
      rw [Rfc.madeUp, List.flatMap_cons, List.flatMap_map]
      exact congrArg (fun tail => empty.toList.map Sum.inr ++ tail) projected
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
      change List.Forall₂ udpPullReading.up [.answer (.inr (.Up report))]
        ((udpPullForm facts).madeUp (.reportPull none :: events.map .base))
      rw [outputMap none, hout]
      exact .cons (by cases made with | cons reads _ => exact reads) .nil
    | Nothing | Taken =>
      have hout : outputs = [] := List.forall₂_nil_left_iff.mp made
      simp only [udpAddressedPullEvents, outputMap, hout]
      exact .cons rfl .nil
  · change events.flatMap Udp.Host.ResolutionEvent.down = [] at down
    simp only [udpAddressedPullEvents, udpPullForm, Rfc.madeDown, List.flatMap_cons,
      List.flatMap_map, List.nil_append, downs, List.filterMap_cons, Ev.asDown,
      List.filterMap_nil]
    change List.Forall₂ udpPullReading.down [] (events.flatMap Udp.Host.ResolutionEvent.down)
    rw [down]
    exact .nil

private theorem downs_lift_udp (history : List UdpBaseHistoryItem) :
    downs (history.map liftUdpHistory) = downs history := by
  induction history with
  | nil => rfl
  | cons event rest ih =>
    have frame : downs ([event].map liftUdpHistory) = downs [event] := by cases event <;> rfl
    rw [show event :: rest = [event] ++ rest by rfl, List.map_append, downs_append, downs_append, frame, ih]

private theorem ups_project_udp (history : List UdpPullHistoryItem) :
    ups (projectUdpHistory history) = (ups history).filterMap projectUdpTold := by
  induction history with
  | nil => rfl
  | cons event rest ih =>
    have extended := congrArg (fun tail => (ups (projectUdpHistory [event])) ++ tail) ih
    have frame : ups (projectUdpHistory [event]) = (ups [event]).filterMap projectUdpTold := by
      cases event with
      | up value =>
        cases choice : projectUdpTold value <;>
          simp only [projectUdpHistory, projectUdpHistoryItem, choice, List.filterMap_cons,
            List.filterMap_nil, Option.map_none, Option.map_some, ups, Ev.asUp]
      | above w =>
        cases w with
        | call q => cases q <;> rfl
        | unit | request | refusal => rfl
      | lost value =>
        cases choice : projectUdpTold value <;>
          simp only [projectUdpHistory, projectUdpHistoryItem, choice, List.filterMap_cons,
            List.filterMap_nil, Option.map_none, Option.map_some, ups, Ev.asUp]
      | below | offered | unsent | down | deferred | released | failedUp | failed | resolving | waiting => rfl
    rw [frame] at extended
    rw [show event :: rest = [event] ++ rest by rfl, projectUdpHistory_append, ups_append, ups_append,
      List.filterMap_append, frame]
    exact extended

private theorem project_append_lift (done : List UdpPullHistoryItem) (event : UdpBaseHistoryItem) :
    projectUdpHistory (done ++ [liftUdpHistory event]) = projectUdpHistory done ++ [event] := by
  rw [projectUdpHistory_append]
  simp [projectUdpHistory, project_lift_history_item]

private theorem tookBelow_lift_udp (done : List UdpPullHistoryItem) (step : List UdpBaseHistoryItem) :
    tookBelow udpPullReading done (step.map liftUdpHistory) =
      tookBelow Udp.Host.udpResolutionReading (projectUdpHistory done) step := by
  induction step generalizing done with
  | nil => rfl
  | cons event rest ih =>
    have frame := project_append_lift done event
    rw [List.map_cons]
    cases event <;> dsimp only [liftUdpHistory, tookBelow] <;>
      dsimp only [liftUdpHistory] at frame <;> rw [ih, frame] <;> rfl

private theorem lift_udp_above_eq (done : List UdpPullHistoryItem) (value : Asked layer.NoUnit Ur Qy) :
    udpPullReading.above (ups done) (liftUdpAsked value) =
      .inl (Udp.Host.udpResolutionReading.above (ups (projectUdpHistory done)) value) := by
  rw [ups_project_udp]
  cases value with
  | unit rq _ | request rq => cases rq
  | call _ | refusal _ => rfl

private theorem tookAbove_lift_udp (done : List UdpPullHistoryItem) (step : List UdpBaseHistoryItem) :
    tookAbove udpPullReading done (step.map liftUdpHistory) =
      (tookAbove Udp.Host.udpResolutionReading (projectUdpHistory done) step).map Sum.inl := by
  induction step generalizing done with
  | nil => rfl
  | cons event rest ih =>
    have frame := project_append_lift done event
    rw [List.map_cons]
    cases event with
    | above value =>
      dsimp only [liftUdpHistory, tookAbove] at frame ⊢
      rw [lift_udp_above_eq, ih, frame]
      rfl
    | below | offered | unsent | up | down | deferred | lost | released | failedUp | failed | resolving | waiting =>
      dsimp only [liftUdpHistory, tookAbove] at frame ⊢
      rw [ih, frame]
      rfl

private theorem ups_lift_udp (step : List UdpBaseHistoryItem) :
    ups (step.map liftUdpHistory) = (ups step).map liftUdpTold := by
  induction step with
  | nil => rfl
  | cons event rest ih =>
    have frame : ups ([event].map liftUdpHistory) = (ups [event]).map liftUdpTold := by cases event <;> rfl
    rw [show event :: rest = [event] ++ rest by rfl, List.map_append, ups_append, ups_append,
      List.map_append, frame, ih]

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
  apply kept_append_read before
  · change (Udp.Host.formWithResolution Msg facts).Allowed (udpPullLog (log ++ _))
    simpa only [udpPullLog_append, udpPullLog_map_base] using baseAfter.allowed
  · rw [tookBelow_lift_udp, ← below, List.flatMap_map]
    rfl
  · rw [tookAbove_lift_udp, ← above, List.flatMap_map]
    exact flatMap_map_udp events (Udp.Host.formWithResolution Msg facts).above Sum.inl
  · rw [ups_lift_udp, Rfc.madeUp, List.flatMap_map]
    have output := flatMap_map_udp events (Udp.Host.formWithResolution Msg facts).up
      (Sum.inl : Udp.Host.Up Msg → Sum (Udp.Host.Up Msg) Bool)
    change List.Forall₂ udpPullReading.up ((ups step).map liftUdpTold)
      (events.flatMap (fun e => ((Udp.Host.formWithResolution Msg facts).up e).map Sum.inl))
    rw [output]
    exact forall₂_map_udp liftUdpTold Sum.inl
      (fun _ _ read => by simpa only [udpPullReading, project_lift_told] using read) up
  · rw [downs_lift_udp, Rfc.madeDown, List.flatMap_map]
    exact down

#print axioms kept_append_udp_addressed_pull
#print axioms kept_append_udp_base

end UdpLayerTop
