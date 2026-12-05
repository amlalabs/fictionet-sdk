module
public import Http1Engine.Lemmas.OverPipe.StreamsAccess
@[expose] public section

/-! # The engine takes the one event `Over` steps it with

`Over::poll` steps its user only after the user's `Room` said yes, with a
source of one event, and drops the source the step hands back
(`Streams.Over.RoomLaw`). `room_law`: the HTTP/1 engine's step from below
takes that event. Its `Room` is `room_below`, which the clock step that
opens every step leaves as it was, so the step's loop pulls the event.

`one_step`: such a step is the engine's own steps (`entry_below_post`) with
that event taken once, by one `take_below`, and nothing else taken. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineOverPipe

open Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- **The `Room` law.** A step from below of an engine whose `Room` said yes,
with a source of one event, takes the event: the source comes back empty. -/
theorem room_law :
    Streams.Over.RoomLaw
      (Http1.Insts.Fictionet_codecMachineSMUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (Http1.Insts.Fictionet_codecMachineRoomUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC) :=
  fun u now ev x u₁ rest hroom hstep =>
    step_one_takes aR aM cB hH kK cC u u₁ now ev x rest hroom hstep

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

/-- A step from below with one event that it took is the engine's own steps
(`entry_below_post`) in which exactly that event is taken. -/
theorem one_step (u u₁ : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time)
    (ev : fictionet_interface_byte_stream.Event B) (x : Option fictionet_core.Time)
    (h : Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC (Streams.Over.one B) u
      now (some ev : One B) = ok (x, u₁, (none : One B))) :
    ∃ d : OneStepData B H K C HEAD LINES PENDING USER WIRE,
      OneStepPost aR aM cB hH kK cC u u₁ ev d := by
  obtain ⟨d, hp⟩ := entry_below_post aR aM cB hH kK cC u u₁ now (One B) (Streams.Over.one B)
    (some ev) none x h
  refine ⟨{
    len := d.len, st := d.st, kind := d.kind, tm := d.now, evs := d.ev, did := d.did
  }, {
    st0 := hp.st0
    stL := hp.stL
    steps := hp.steps
    taken := ?_
  }⟩
  rw [hp.items_eq]
  -- What a source of one event hands out: that event, once.
  have hfeeds := hp.feeds
  have hend := hp.src_end
  generalize d.items = items at hfeeds hend ⊢
  match items with
  | [] =>
    exfalso
    simp only [List.length_nil] at hend
    rcases hend with h' | h'
    · rw [hp.ss0] at h'; cases h'
    · rw [hp.ss0, one_next_some] at h'; simp at h'
  | [a] =>
    have h1 := hfeeds 0 (by simp)
    rw [hp.ss0, one_next_some'] at h1
    simp only [ok_eq_ok, Prod.mk.injEq, Option.some.injEq] at h1
    simp [h1.1]
  | a :: b :: rest =>
    exfalso
    have h1 := hfeeds 0 (by simp)
    have h2 := hfeeds 1 (by simp)
    rw [hp.ss0, one_next_some'] at h1
    simp only [ok_eq_ok, Prod.mk.injEq] at h1
    rw [← h1.2, one_next_none'] at h2
    simp at h2

end Http1EngineOverPipe
