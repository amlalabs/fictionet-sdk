module

public import ByteStream.ServiceProgress

@[expose] public section

namespace ByteStream.Service

namespace Satisfiable

/-- A finite endpoint witness. It stores the configuration and live state;
no history, lease table, grant counter or monotone identifier is retained. -/
structure Provider where
  config : Config
  state : State := {}

def impl : Implementation where
  Machine := Provider
  create c := some ⟨c, {}⟩
  call s input :=
    let (output, next) := call s.config s.state input
    some (output, ⟨s.config, next⟩)
  view s := s.state
  writeRoom s := decide (roomWrite s.config s.state)
  receiveRoom s := decide (roomReceive s.config s.state)
  holds s := holds s.config s.state
  holdsWire s := holdsWire s.config s.state
  retire s := if s.state.retirable then none else some s

theorem config_preserved {c : Config} {s : impl.Machine} (run : impl.Reachable c s) :
    s.config = c := by
  induction run with
  | initial hc => cases hc; rfl
  | step _ hc ih => cases hc; exact ih

theorem Provider.obligations : Obligations impl where
  initial c := ⟨⟨c, {}⟩, rfl, rfl⟩
  calls c s input run := by
    have cfg := config_preserved run
    exact ⟨(call c s.state input).1, ⟨s.config, (call c s.state input).2⟩,
      by simp [impl, cfg], by simp [impl]⟩
  observations c s run := by
    have cfg := config_preserved run
    subst c
    exact ⟨rfl, rfl, rfl, rfl⟩
  retirement _ _ _ := rfl

def run : Provider → List Input → Option (List Output × Provider)
  | s, [] => some ([], s)
  | s, input :: rest => do
    let (output, next) ← impl.call s input
    let (outputs, last) ← run next rest
    pure (output :: outputs, last)

def limits : Ownership.Limits := ⟨2, 6, 3, 8⟩
def config : Config := ⟨limits, limits⟩
def first : Range := ⟨[1, 2, 3], 8⟩
def second : Range := ⟨[4, 5, 6], 8⟩
def third : Range := ⟨[7], 8⟩
def failure : Failure := ⟨7⟩

/-- Both slots and the byte budget fill. The refused third write stays
outside the endpoint. Finish is still accepted, and the barrier follows
the two accepted ranges. Nothing calls request, grant or release. -/
example : (run ⟨config, {}⟩
    [.submit (.write first), .submit (.write second), .submit (.write third),
     .submit .finishWrite, .transmit, .transmit, .transmit, .pull, .pull]).map Prod.fst =
    some [.submitted true, .submitted true, .submitted false, .submitted true,
      .wire (some (.data first)), .wire (some (.data second)),
      .wire (some .finishWrite), .event (some .writeFinished), .event none] := by decide

/-- A small view of an oversized backing allocation is refused. The
failed admission consumes neither a descriptor nor visible-byte room. -/
example : (run ⟨config, {}⟩
    [.submit (.write ⟨[1], 9⟩), .submit (.write first), .transmit]).map Prod.fst =
    some [.submitted false, .submitted true, .wire (some (.data first))] := by decide

/-- A receive reset leaves the sending direction usable. It produces a
read failure, never a clean receive end or a write completion by itself. -/
example : (run ⟨config, {}⟩
    [.receive (.readFailed failure), .submit (.write first), .submit .finishWrite,
     .transmit, .transmit, .pull, .pull, .pull]).map Prod.fst =
    some [.received true, .submitted true, .submitted true,
      .wire (some (.data first)), .wire (some .finishWrite),
      .event (some (.readFailed failure)), .event (some .writeFinished), .event none] := by decide

/-- A send failure does not discard bytes in the receiving direction.
The receiving user's data and clean end still arrive in that order. -/
example : (run ⟨config, {}⟩
    [.receive (.data first), .receive (.writeFailed failure), .receive (.ended .normal),
     .pull, .pull, .pull, .pull]).map Prod.fst =
    some [.received true, .received true, .received true,
      .event (some (.writeFailed failure)), .event (some (.data first)),
      .event (some (.ended .normal)), .event none] := by decide

/-- Observed receive completion survives a later connection failure.
This run checks the finite witness, while ended_complete proves the law
for every run and for both directions. -/
example : (run ⟨config, {}⟩
    [.receive (.data first), .receive (.ended .normal), .pull, .pull,
     .receive (.failed failure), .pull]).map (fun r => (r.1, r.2.state.recv.ended)) =
    some ([.received true, .received true, .event (some (.data first)),
      .event (some (.ended .normal)), .received true,
      .event (some (.failed failure))], true) := by decide

/-- Close waits for accepted outgoing bytes and their local barrier.
Retirement waits additionally for the lower disposal handoff. -/
example : (run ⟨config, {}⟩
    [.submit (.write first), .submit .close, .pull, .transmit, .transmit,
     .pull, .pull]).map (fun r => (r.1, r.2.state.retirable)) =
    some ([.submitted true, .submitted true, .event none,
      .wire (some (.data first)), .wire (some .finishWrite),
      .event (some .writeFinished), .event (some .closed)], false) := by decide

example : (run ⟨config, {}⟩
    [.submit (.write first), .submit .close, .transmit, .transmit,
     .pull, .pull, .transmit]).map (fun r => (r.2.state.retirable, (impl.retire r.2).isNone)) =
    some (true, true) := by decide

/-- Abort can discard pending ranges but cannot report WriteFinished.
The upper source is terminal after Closed, even if later callers retry. -/
example : (run ⟨config, {}⟩
    [.submit (.write first), .receive (.data second), .submit .abort, .pull,
     .transmit, .submit (.write third), .receive (.data first), .pull]).map Prod.fst =
    some [.submitted true, .received true, .submitted true, .event (some .closed),
      .wire (some .dispose), .submitted false, .received false, .event none] := by decide

end Satisfiable

#print axioms Satisfiable.Provider.obligations

end ByteStream.Service
