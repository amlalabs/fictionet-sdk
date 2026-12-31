import RfcFormUdp.ResolutionForm
import RfcFormUdp.ResolutionReading
import UdpLayer.Lemmas.Bridge

/-! # UDP's items among those of a larger form

A form with other calls beside UDP's has UDP's calls and answers as `ask` and `told` say (`crossedAs`), and UDP's
events as `event` says. When its reading reads them as UDP's own reading does (`ReadsAs`), and it has the events with
what they take and give (`HasEvents`), then what UDP's own steps add to a log and to what crossed keeps the larger
form's log given (`kept_append_crossed`). -/

open Aeneas Aeneas.Std Result UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {E Q A U W : Type}

/-- What UDP hands up, with its answer `a` as `told a`. -/
def toldAs (told : An → A) : Told Ab An Nr → Told Ab A Nr
  | .record value => .record value
  | .answer value => .answer (told value)
  | .never reason => .never reason

/-- What UDP is asked, with its call `q` as `ask q`. -/
def askedAs (ask : Qy → Q) : Asked fictionet_core.layer.NoUnit Ur Qy → Asked fictionet_core.layer.NoUnit Ur Q
  | .unit rq bytes => .unit rq bytes
  | .request rq => .request rq
  | .call value => .call (ask value)
  | .refusal reason => .refusal reason

/-- What crossed UDP, with its calls and answers as `ask` and `told` have them. -/
def crossedAs (ask : Qy → Q) (told : An → A) :
    Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr →
      Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A Nr
  | .below value => .below value
  | .offered value => .offered value
  | .unsent reason => .unsent reason
  | .up value => .up (toldAs told value)
  | .above value => .above (askedAs ask value)
  | .down value => .down value
  | .deferred time => .deferred time
  | .lost value => .lost (toldAs told value)
  | .released => .released
  | .failedUp token => .failedUp token
  | .failed token => .failed token
  | .resolving token => .resolving token
  | .waiting token => .waiting token

theorem crossedAs_id : crossedAs id id = id := by
  funext item
  cases item with
  | up value | lost value => cases value <;> rfl
  | above value => cases value <;> rfl
  | _ => rfl

variable {ask : Qy → Q} {told : An → A} {event : ResolutionEvent Msg → E}
  {r : Rfc E (FromIp Msg ⊕ ResolutionInput) (Up Msg ⊕ U) (Call ⊕ W) ToIp}
  {rd : Reading (FromIp Msg ⊕ ResolutionInput) (Up Msg ⊕ U) (Call ⊕ W) ToIp (Took Bl Nr) (Told Ab A Nr)
    (Asked fictionet_core.layer.NoUnit Ur Q) (Item Rd Rf)}

/-- `rd` reads UDP's items as `udpResolutionReading` does, after `project` takes UDP's out of what was handed up. -/
structure ReadsAs (rd : Reading (FromIp Msg ⊕ ResolutionInput) (Up Msg ⊕ U) (Call ⊕ W) ToIp (Took Bl Nr) (Told Ab A Nr)
      (Asked fictionet_core.layer.NoUnit Ur Q) (Item Rd Rf))
    (ask : Qy → Q) (told : An → A) (project : Told Ab A Nr → Option (Told Ab An Nr)) : Prop where
  below : rd.below = udpResolutionReading.below
  above : ∀ past asked, rd.above past (askedAs ask asked) = .inl (udpResolutionReading.above (past.filterMap project) asked)
  up : ∀ {said output}, udpResolutionReading.up said output → rd.up (toldAs told said) (.inl output)
  down : rd.down = udpResolutionReading.down
  released : rd.released = none
  deferred : rd.deferred = udpResolutionReading.deferred
  failed : rd.failed = udpResolutionReading.failed
  waiting : rd.waiting = udpResolutionReading.waiting
  projects : ∀ said, project (toldAs told said) = some said

/-- `r` has UDP's events, with what they take and give. -/
structure HasEvents (r : Rfc E (FromIp Msg ⊕ ResolutionInput) (Up Msg ⊕ U) (Call ⊕ W) ToIp)
    (event : ResolutionEvent Msg → E) : Prop where
  below : ∀ e, r.below (event e) = e.below
  above : ∀ e, r.above (event e) = e.above.map .inl
  up : ∀ e, r.up (event e) = e.up.map .inl
  down : ∀ e, r.down (event e) = e.down

/-- UDP's part of what crossed is `history`. -/
structure Projects (project : Told Ab A Nr → Option (Told Ab An Nr)) (history : UdpHistory)
    (whole : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A Nr)) : Prop where
  ups : Calls.ups history = (Calls.ups whole).filterMap project
  downs : Calls.downs history = Calls.downs whole

theorem ups_crossedAs (step : UdpHistory) : ups (step.map (crossedAs ask told)) = (ups step).map (toldAs told) := by
  simp only [ups, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr fun item _ => by cases item <;> rfl

theorem downs_crossedAs (step : UdpHistory) : downs (step.map (crossedAs ask told)) = downs step := by
  simp only [downs, List.filterMap_map]
  exact List.filterMap_congr fun item _ => by cases item <;> rfl

variable {project : Told Ab A Nr → Option (Told Ab An Nr)} {history : UdpHistory}
  {whole : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A Nr)}

theorem Projects.append (holds : Projects project history whole) (reads : ReadsAs rd ask told project) (step : UdpHistory) :
    Projects project (history ++ step) (whole ++ step.map (crossedAs ask told)) where
  ups := by
    simp [ups_append, holds.ups, ups_crossedAs, List.filterMap_map, reads.projects]
  downs := by rw [downs_append, downs_append, holds.downs, downs_crossedAs]

theorem ReadsAs.tookBelow (reads : ReadsAs rd ask told project) (holds : Projects project history whole) (step : UdpHistory) :
    Calls.tookBelow rd whole (step.map (crossedAs ask told)) = Calls.tookBelow udpResolutionReading history step := by
  induction step generalizing history whole with
  | nil => rfl
  | cons item rest ih =>
    have after := ih (holds.append reads [item])
    cases item <;> simp_all [Calls.tookBelow, crossedAs, reads.below, holds.downs, reads.deferred, reads.failed, reads.waiting]

theorem ReadsAs.tookAbove (reads : ReadsAs rd ask told project) (holds : Projects project history whole) (step : UdpHistory) :
    Calls.tookAbove rd whole (step.map (crossedAs ask told)) =
      (Calls.tookAbove udpResolutionReading history step).map .inl := by
  induction step generalizing history whole with
  | nil => rfl
  | cons item rest ih =>
    have after := ih (holds.append reads [item])
    cases item <;>
      simp_all [Calls.tookAbove, crossedAs, reads.above, holds.ups, reads.released, udpResolutionReading, withResolution, udpReading]

/-- UDP's own steps keep the log of the larger form given. -/
theorem kept_append_crossed (reads : ReadsAs rd ask told project) (has : HasEvents r event)
    (holds : Projects project history whole) {log : List E} (before : Kept r rd log whole)
    {es : List (ResolutionEvent Msg)} (allowed : r.Allowed (log ++ es.map event)) {step : UdpHistory}
    (below : es.flatMap ResolutionEvent.below = tookBelow udpResolutionReading history step)
    (above : es.flatMap ResolutionEvent.above = tookAbove udpResolutionReading history step)
    (up : List.Forall₂ udpResolutionReading.up (ups step) (es.flatMap ResolutionEvent.up))
    (down : List.Forall₂ udpResolutionReading.down (downs step) (es.flatMap ResolutionEvent.down)) :
    Kept r rd (log ++ es.map event) (whole ++ step.map (crossedAs ask told)) := by
  refine extend_kept before allowed ?_ ?_ ?_ ?_
  · simp only [List.flatMap_map, has.below, reads.tookBelow holds, below]
  · simp only [List.flatMap_map, has.above, reads.tookAbove holds, ← above, List.map_flatMap]
  · simp only [List.flatMap_map, has.up, ups_crossedAs, ← List.map_flatMap]
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (up.imp fun _ _ => reads.up))
  · simpa only [List.flatMap_map, has.down, downs_crossedAs, reads.down] using down

end UdpLayerTop
