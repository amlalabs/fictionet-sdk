module
public import Http1Engine.Lemmas.OverPipe.StreamsAccess
public import Http1Engine.Effect.Http1.TakeEvent
@[expose] public section

/-! # Taking the event returned by the stream adapter

A caller checks room before requesting an event. One `take_event` then
runs the clock step, takes that event once, and settles enabled work. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineOverPipe

open Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- The clock step leaves the engine's receive room unchanged. -/
theorem time_room (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time)
    (h : rules.Http1.time aR aM cB hH kK cC s now = ok s') :
    rules.Http1.room_below aR aM cB hH kK cC s' = rules.Http1.room_below aR aM cB hH kK cC s :=
  Http1EngineRuns.http1_time_room_below aR aM cB hH kK cC s s' now h

/-- Trace data of a single-event step from below. -/
structure OneStepData (B H K C : Type) (HEAD LINES PENDING USER WIRE : Usize) where
  len : Nat
  st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE
  kind : Nat → Nat
  tm : Nat → fictionet_core.Time
  evs : Nat → fictionet_interface_byte_stream.Event B
  did : Nat → Bool

/-- Postcondition of a single-event step from below. -/
structure OneStepPost (u u₁ : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_interface_byte_stream.Event B)
    (d : OneStepData B H K C HEAD LINES PENDING USER WIRE) : Prop where
  st0 : d.st 0 = u
  stL : d.st d.len = u₁
  steps : ∀ i < d.len, match d.kind i with
    | 0 => rules.Http1.time aR aM cB hH kK cC (d.st i) (d.tm i) = ok (d.st (i + 1))
    | 1 => rules.Http1.room_below aR aM cB hH kK cC (d.st i) = ok true ∧
           rules.Http1.take_below aR aM cB hH kK cC (d.st i) (d.evs i) = ok (d.st (i + 1))
    | 2 => rules.Http1.advance aR aM cB hH kK cC (d.st i) = ok (d.did i, d.st (i + 1))
    | _ => False
  taken : ((List.range d.len).filter fun i => d.kind i = 1).map d.evs = [ev]

/-- An admitted `take_event` is a run that takes exactly the supplied event. -/
theorem one_step (u u₁ : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time)
    (ev : fictionet_interface_byte_stream.Event B)
    (hroom : rules.Http1.room_below aR aM cB hH kK cC u = ok true)
    (h : Http1.take_event aR aM cB hH kK cC u now ev = ok u₁) :
    ∃ d : OneStepData B H K C HEAD LINES PENDING USER WIRE,
      OneStepPost aR aM cB hH kK cC u u₁ ev d := by
  obtain ⟨timed, fed, did, readback⟩ := Http1EngineRuns.take_event_readback
    aR aM cB hH kK cC u u₁ now ev h
  have hroomTimed : rules.Http1.room_below aR aM cB hH kK cC timed = ok true :=
    (time_room aR aM cB hH kK cC u timed now readback.time).trans hroom
  obtain ⟨tailSteps, htail, tailKind⟩ := settle_loop_run aR aM cB hH kK cC
    (StepBelow aR aM cB hH kK cC) (fun d => { now := now, ev := .Closed, did := d })
    (fun _ _ _ ha => ha) fed false (did, u₁) (settle_eq aR aM cB hH kK cC fed ▸ readback.settle)
  let clockPay : BelowPay B := { now := now, ev := .Closed, did := false }
  let inputPay : BelowPay B := { now := now, ev := ev, did := false }
  let steps := (0, clockPay, timed) :: (1, inputPay, fed) :: tailSteps
  have hrun : Run (StepBelow aR aM cB hH kK cC) u steps u₁ :=
    .cons readback.time (.cons ⟨hroomTimed, readback.feed⟩ htail)
  let defaultStep : Nat × BelowPay B × Http1 B H K C HEAD LINES PENDING USER WIRE :=
    (0, clockPay, u)
  obtain ⟨hsteps, hlast⟩ := hrun.steps defaultStep
  have htailEmpty : tailSteps.filter (fun e => e.1 = 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp [tailKind e he]
  refine ⟨{
    len := steps.length
    st := stOf u steps
    kind := fun i => (nth defaultStep steps i).1
    tm := fun i => (nth defaultStep steps i).2.1.now
    evs := fun i => (nth defaultStep steps i).2.1.ev
    did := fun i => (nth defaultStep steps i).2.1.did
  }, {
    st0 := rfl
    stL := hlast
    steps := hsteps
    taken := ?_
  }⟩
  rw [range_filter_map defaultStep (fun e => decide (e.1 = 1)) (fun e => e.2.1.ev) steps]
  simp [steps, htailEmpty, inputPay]

end Http1EngineOverPipe
