import TlsByteStream
import TlsRecordFraming

/-!
The TLS stream ingress keeps one owned range and one partial or ready
record. The unread suffix keeps the original backing charge until its last
byte is consumed. This specification charges a coalesced record buffer;
it does not assume that adjacent stream ranges share an allocation.

Terminal read events must wait behind held bytes and ready records.
The existing control mapping supplies unauthenticated transport end.
TLS-over-QUIC uses CRYPTO, not this record adapter.
-/

namespace TlsEngine.ByteStream

open _root_.ByteStream.Service
open _root_.ByteStream.Ownership
open RecordFraming

structure Ingress where
  frame : Framer := RecordFraming.initial
  held : Option Range := none
deriving DecidableEq, Repr

def Ingress.room (s : Ingress) : Bool :=
  s.held.isNone && RecordFraming.room s.frame

def Ingress.admit (c : Limits) (s : Ingress) (span : Range) : Option Ingress :=
  if s.room ∧ span.footprint.Fits c then some { s with held := some span }
  else none

def tailOwner (span : Range) (rest : Bytes) : Option Range :=
  if rest.isEmpty then none else some { span with bytes := rest }

def Ingress.advance (s : Ingress) : Option Ingress := do
  let span ← s.held
  match span.bytes with
  | [] => none
  | b :: rest =>
    let next ← RecordFraming.push s.frame b
    pure ⟨next, tailOwner span rest⟩

def Ingress.emit (s : Ingress) : Option (Bytes × Ingress) := do
  let (wire, next) ← RecordFraming.pop s.frame
  pure (wire, { s with frame := next })

def Ingress.Valid (c : Limits) (s : Ingress) : Prop :=
  RecordFraming.Valid s.frame ∧ ∀ span, s.held = some span → span.footprint.Fits c

def Ingress.pending (s : Ingress) : Bytes :=
  RecordFraming.pending s.frame ++ (s.held.map (·.bytes)).getD []

def Ingress.backing (s : Ingress) : Nat := (s.held.map (·.backing)).getD 0

theorem ingress_initial (c : Limits) : Ingress.Valid c {} := by
  simp [Ingress.Valid, RecordFraming.initial, RecordFraming.Valid]

theorem ingress_room_accepts (c : Limits) (s : Ingress) (span : Range)
    (available : s.room = true) (fits : span.footprint.Fits c) :
    s.admit c span = some { s with held := some span } := by
  simp [Ingress.admit, available, fits]

theorem ingress_admit_valid {c : Limits} {s next : Ingress} {span : Range}
    (valid : s.Valid c) (taken : s.admit c span = some next) : next.Valid c := by
  simp only [Ingress.admit] at taken
  split at taken
  · rename_i accepted
    cases taken
    exact ⟨valid.1, by intro r same; cases same; exact accepted.2⟩
  · contradiction

theorem tailOwner_valid {c : Limits} {span : Range} {b : UInt8} {rest : Bytes}
    (fits : span.footprint.Fits c) (bytes : span.bytes = b :: rest) :
    ∀ next, tailOwner span rest = some next → next.footprint.Fits c := by
  intro next taken
  unfold tailOwner at taken
  split at taken
  · contradiction
  · rename_i nonempty
    cases taken
    rcases fits with ⟨_, size, backing⟩
    change 0 < rest.length ∧ rest.length ≤ c.segment ∧ span.backing ≤ c.backing
    have positive : 0 < rest.length := by
      cases rest <;> simp_all
    have limit : rest.length + 1 ≤ c.segment := by
      simpa [_root_.ByteStream.Transfer.Range.footprint, bytes] using size
    exact ⟨positive, by omega, backing⟩

theorem ingress_advance_valid {c : Limits} {s next : Ingress}
    (valid : s.Valid c) (taken : s.advance = some next) : next.Valid c := by
  cases held : s.held with
  | none => simp [Ingress.advance, held] at taken
  | some span =>
    cases bytes : span.bytes with
    | nil => simp [Ingress.advance, held, bytes] at taken
    | cons b rest =>
      cases pushed : RecordFraming.push s.frame b with
      | none => simp [Ingress.advance, held, bytes, pushed] at taken
      | some frame =>
        simp [Ingress.advance, held, bytes, pushed] at taken
        cases taken
        exact ⟨RecordFraming.push_valid valid.1 pushed,
          tailOwner_valid (valid.2 span held) bytes⟩

theorem ingress_emit_valid {c : Limits} {s next : Ingress} {wire : Bytes}
    (valid : s.Valid c) (taken : s.emit = some (wire, next)) :
    next.Valid c ∧ next.held = s.held := by
  unfold Ingress.emit at taken
  cases popped : RecordFraming.pop s.frame with
  | none => simp [popped] at taken
  | some result =>
    rcases result with ⟨bytes, frame⟩
    simp only [popped, Option.pure_def] at taken
    rcases taken with ⟨rfl, rfl⟩
    have reset := (pop_pending popped).2
    rw [reset]
    exact ⟨⟨trivial, valid.2⟩, rfl⟩

theorem tailOwner_bytes (span : Range) (rest : Bytes) :
    ((tailOwner span rest).map (·.bytes)).getD [] = rest := by
  cases rest <;> simp [tailOwner]

theorem ingress_advance_conserves {s next : Ingress}
    (taken : s.advance = some next) : next.pending = s.pending := by
  cases held : s.held with
  | none => simp [Ingress.advance, held] at taken
  | some span =>
    cases bytes : span.bytes with
    | nil => simp [Ingress.advance, held, bytes] at taken
    | cons b rest =>
      cases pushed : RecordFraming.push s.frame b with
      | none => simp [Ingress.advance, held, bytes, pushed] at taken
      | some frame =>
        simp [Ingress.advance, held, bytes, pushed] at taken
        cases taken
        simp only [Ingress.pending, tailOwner_bytes, held, Option.map_some,
          Option.getD_some, bytes]
        rw [push_pending pushed]
        simp [List.append_assoc]

theorem ingress_emit_conserves {s next : Ingress} {wire : Bytes}
    (taken : s.emit = some (wire, next)) :
    s.pending = wire ++ next.pending := by
  unfold Ingress.emit at taken
  cases popped : RecordFraming.pop s.frame with
  | none => simp [popped] at taken
  | some result =>
    rcases result with ⟨bytes, frame⟩
    simp only [popped, Option.pure_def] at taken
    rcases taken with ⟨rfl, rfl⟩
    rcases pop_pending popped with ⟨same, rfl⟩
    simp only [Ingress.pending]
    rw [same]
    rfl

/-- Full backing, not just unread visible bytes, remains charged. The
one coalesced record is charged separately. -/
theorem ingress_memory {c : Limits} {s : Ingress} (valid : s.Valid c) :
    s.backing + (RecordFraming.pending s.frame).length ≤ c.backing + 16645 := by
  have record := RecordFraming.memory valid.1
  cases held : s.held with
  | none => simp [Ingress.backing, held]; omega
  | some span =>
    have bound := (valid.2 span held).2.2
    simp only [Ingress.backing, held, Option.map_some, Option.getD_some]
    exact Nat.add_le_add bound record

/-- Submitting a framed record has an actual endpoint transition whenever
the existing effect reserve is free. The unread range owner is unchanged. -/
theorem ingress_record_taken {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {e : Endpoint} (reach : Reachable w k cfg e)
    {s next : Ingress} {wire : Bytes} (emitted : s.emit = some (wire, next))
    (reads : Reading cfg e.connection)
    (reserve : e.output.length + (cfg.ticketLimit + 6) ≤ cfg.outputLimit) :
    ∃ nextEndpoint, Transition w k cfg e (.input (.record wire)) .silent nextEndpoint ∧
      s.pending = wire ++ next.pending := by
  obtain ⟨endpoint, step⟩ := reachable_takes_arrival supported reach (.record wire) reads reserve
    (fun _ h => by cases h)
  exact ⟨endpoint, step, ingress_emit_conserves emitted⟩

/-- A framed overflow takes the same real abort path as other fatal record
errors. The proof needs neither a body nor an unconstrained codec premise. -/
theorem overflow_aborts {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {wire : Bytes} {effects : List Effect}
    (decoded : decodeRecord wire = .error 22) (running : c.failed = false)
    (reading : c.readClosed = false) (step : Step w k cfg c (.record wire) d effects) :
    Abort w k cfg c 22 d effects := by
  cases step
  case receive =>
    rename_i parsed _
    simp [decoded] at parsed
  case malformedRecord =>
    rename_i parsed aborted
    rw [decoded] at parsed
    cases parsed
    exact aborted
  case ignored =>
    rename_i stopped
    simp [running, reading] at stopped

theorem ingress_admit_conserves {c : Limits} {s next : Ingress} {span : Range}
    (taken : s.admit c span = some next) :
    next.pending = s.pending ++ span.bytes := by
  unfold Ingress.admit at taken
  split at taken
  · rename_i accepted
    cases taken
    have empty : s.held = none := by
      have room := accepted.1
      simp [Ingress.room] at room
      exact room.1
    simp [Ingress.pending, empty]
  · contradiction

theorem ingress_held_progress {c : Limits} {s : Ingress} {span : Range}
    (valid : s.Valid c) (held : s.held = some span)
    (available : RecordFraming.room s.frame = true) :
    ∃ next, s.advance = some next := by
  have nonempty := (valid.2 span held).1
  cases bytes : span.bytes with
  | nil => simp [_root_.ByteStream.Transfer.Range.footprint, bytes] at nonempty
  | cons b rest =>
    obtain ⟨frame, pushed⟩ := RecordFraming.room_accepts s.frame b available
    exact ⟨⟨frame, tailOwner span rest⟩, by simp [Ingress.advance, held, bytes, pushed]⟩

/-- Read end cannot overtake a held range or a ready record. A partial
record is passed to TLS as transportEnd, never as a fabricated record or
an authenticated close_notify. Write loss may terminate immediately. -/
def orderedControl (s : Ingress) : Event → Prop
  | .ended _ | .readFailed _ => s.room = true
  | _ => True

inductive IngressAction where
  | event (value : Event)
  | advance
  | record
  | drain

/-- Record removal and endpoint admission are one transition. If TLS has
no output room, the ready record and unread owner both remain in ingress. -/
inductive IngressStep (w : Codec) (k : Crypto) (cfg : Config) (limits : Limits) :
    Ingress × Endpoint → IngressAction → Ingress × Endpoint → Prop where
  | data {s next : Ingress} {endpoint : Endpoint} {span : Range} :
      s.admit limits span = some next →
      IngressStep w k cfg limits (s, endpoint) (.event (.data span)) (next, endpoint)
  | advance {s next : Ingress} {endpoint : Endpoint} :
      s.advance = some next →
      IngressStep w k cfg limits (s, endpoint) .advance (next, endpoint)
  | record {s next : Ingress} {endpoint nextEndpoint : Endpoint} {wire : Bytes} :
      s.emit = some (wire, next) →
      Transition w k cfg endpoint (.input (.record wire)) .silent nextEndpoint →
      IngressStep w k cfg limits (s, endpoint) .record (next, nextEndpoint)
  | control {s : Ingress} {endpoint nextEndpoint : Endpoint} {event : Event} {input : Input} :
      controlInput event = some input → orderedControl s event →
      Transition w k cfg endpoint (.input input) .silent nextEndpoint →
      IngressStep w k cfg limits (s, endpoint) (.event event) ({}, nextEndpoint)
  | notice {s : Ingress} {endpoint : Endpoint} {event : Event} :
      event = .writeFinished ∨ event = .closed →
      IngressStep w k cfg limits (s, endpoint) (.event event) (s, endpoint)
  | drain {s : Ingress} {endpoint nextEndpoint : Endpoint} {out : Observation} :
      Transition w k cfg endpoint .drain out nextEndpoint →
      IngressStep w k cfg limits (s, endpoint) .drain (s, nextEndpoint)

theorem IngressStep.valid {w : Codec} {k : Crypto} {cfg : Config} {limits : Limits}
    {s next : Ingress × Endpoint} {action : IngressAction}
    (step : IngressStep w k cfg limits s action next) (valid : s.1.Valid limits) :
    next.1.Valid limits := by
  cases step with
  | data taken => exact ingress_admit_valid valid taken
  | advance taken => exact ingress_advance_valid valid taken
  | record emitted _ => exact (ingress_emit_valid valid emitted).1
  | control => exact ingress_initial limits
  | notice => exact valid
  | drain => exact valid

theorem IngressStep.endpoint {w : Codec} {k : Crypto} {cfg : Config} {limits : Limits}
    {s next : Ingress × Endpoint} {action : IngressAction}
    (step : IngressStep w k cfg limits s action next) (reach : Reachable w k cfg s.2) :
    Reachable w k cfg next.2 := by
  cases step with
  | data => exact reach
  | advance => exact reach
  | record _ transition => exact .step reach transition
  | control _ _ transition => exact .step reach transition
  | notice => exact reach
  | drain transition => exact .step reach transition

theorem ingress_end_ordered {w : Codec} {k : Crypto} {cfg : Config} {limits : Limits}
    {s next : Ingress × Endpoint} {why : ReceiveEnd}
    (step : IngressStep w k cfg limits s (.event (.ended why)) next) :
    s.1.held = none ∧ RecordFraming.room s.1.frame = true := by
  cases step with
  | control _ ordered _ => simpa [orderedControl, Ingress.room] using ordered
  | notice impossible => cases impossible <;> contradiction

inductive IngressReachable (w : Codec) (k : Crypto) (cfg : Config) (limits : Limits) :
    Ingress × Endpoint → Prop where
  | initial : IngressReachable w k cfg limits ({}, TlsEngine.initial cfg)
  | step {s next : Ingress × Endpoint} {action : IngressAction} :
      IngressReachable w k cfg limits s → IngressStep w k cfg limits s action next →
      IngressReachable w k cfg limits next

theorem IngressReachable.valid {w : Codec} {k : Crypto} {cfg : Config} {limits : Limits}
    {s : Ingress × Endpoint} (reach : IngressReachable w k cfg limits s) :
    s.1.Valid limits ∧ Reachable w k cfg s.2 := by
  induction reach with
  | initial => exact ⟨ingress_initial limits, .initial⟩
  | step _ transition ih => exact ⟨transition.valid ih.1, transition.endpoint ih.2⟩

/-- Arbitrary accepted event histories keep one bounded owner plus one
record. TLS connection state and its effect queue have separate bounds. -/
theorem IngressReachable.memory {w : Codec} {k : Crypto} {cfg : Config} {limits : Limits}
    {s : Ingress × Endpoint} (reach : IngressReachable w k cfg limits s) :
    s.1.backing + (RecordFraming.pending s.1.frame).length ≤ limits.backing + 16645 :=
  ingress_memory reach.valid.1

#print axioms IngressReachable.memory
#print axioms ingress_admit_conserves
#print axioms ingress_held_progress
#print axioms IngressStep.valid
#print axioms IngressStep.endpoint
#print axioms ingress_end_ordered

#print axioms ingress_advance_valid
#print axioms ingress_advance_conserves
#print axioms ingress_emit_conserves
#print axioms ingress_memory
#print axioms ingress_record_taken
#print axioms overflow_aborts

end TlsEngine.ByteStream

