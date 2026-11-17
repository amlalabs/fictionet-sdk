import Http3EngineSpec.StreamService

/-!
Local stream opening at the HTTP stream boundary.

RFC 9000 sections 2.1 and 4.6 assign monotonically increasing names separately
to bidirectional and unidirectional streams, subject to the peer's count limit.
Opening is distinct from writing a stream type or an HTTP frame. One retained
request and one completion slot per direction suffice. `OpeningPair` isolates
the directions, so lack of uni credit cannot block a bidi allocation or reads
and writes on streams that are already open.

`request` does not allocate an externally selected name. `complete` chooses the
next name from the actual peer credit. A blocked request stays pending without
producing repeated notifications. Closing remains possible when either slot is
occupied. The completion stays owned here until `take` returns it.
-/

namespace Http3Stream

inductive Direction where
  | bidi | uni
  deriving DecidableEq, Repr

structure OpenRequest where
  epoch : Nat
  ticket : Nat
  direction : Direction
  deriving DecidableEq, Repr

inductive OpenFailure where
  | closed | exhausted
  deriving DecidableEq, Repr

inductive OpenNotice where
  | opened (request : OpenRequest) (key : Key)
  | failed (request : OpenRequest) (reason : OpenFailure)
  deriving DecidableEq, Repr

structure Opening where
  server : Bool
  epoch : Nat
  nextBidi : Nat := 0
  nextUni : Nat := 0
  limitBidi : Nat := 0
  limitUni : Nat := 0
  pending : Option OpenRequest := none
  notice : Option OpenNotice := none
  closed : Bool := false
  deriving DecidableEq, Repr

def nameBound : Nat := 2 ^ 60

def Opening.next (s : Opening) : Direction → Nat
  | .bidi => s.nextBidi
  | .uni => s.nextUni

def Opening.limit (s : Opening) : Direction → Nat
  | .bidi => s.limitBidi
  | .uni => s.limitUni

def Opening.name (s : Opening) (dir : Direction) : Nat :=
  4 * s.next dir + (if s.server then 1 else 0) + (if dir = .uni then 2 else 0)

def Opening.advanceName (s : Opening) : Direction → Opening
  | .bidi => { s with nextBidi := s.nextBidi + 1 }
  | .uni => { s with nextUni := s.nextUni + 1 }

def Opening.Bounded (s : Opening) : Prop :=
  s.nextBidi ≤ nameBound ∧ s.nextUni ≤ nameBound ∧
  s.limitBidi ≤ nameBound ∧ s.limitUni ≤ nameBound ∧
  (s.pending = none ∨ s.notice = none)

inductive OpenAnswer where
  | quiet | changed | blocked
  | refused (reason : Refusal)
  deriving DecidableEq, Repr

def Opening.request (s : Opening) (r : OpenRequest) : OpenAnswer × Opening :=
  if s.closed then (.refused .closed, s)
  else if r.epoch ≠ s.epoch then (.refused .stale, s)
  else if counterBound ≤ r.ticket then (.refused .invalid, s)
  else if s.pending.isSome then (.blocked, s)
  else if s.notice.isSome then (.blocked, s)
  else (.changed, { s with pending := some r })

/-- MAX_STREAMS never lowers an existing grant. -/
def Opening.credit (s : Opening) (dir : Direction) (limit : Nat) : OpenAnswer × Opening :=
  if nameBound < limit then (.refused .invalid, s)
  else if limit ≤ s.limit dir then (.quiet, s)
  else (.changed, match dir with
    | .bidi => { s with limitBidi := limit }
    | .uni => { s with limitUni := limit })

def Opening.finish (s : Opening) (n : OpenNotice) : Opening :=
  { s with pending := none, notice := some n }

/-- No HTTP prefix is produced by this operation. In particular, a control
completion can be acted on before either QPACK stream has opened. -/
def Opening.complete (s : Opening) : OpenAnswer × Opening :=
  if s.notice.isSome then (.quiet, s)
  else match s.pending with
    | none => (.quiet, s)
    | some r =>
      if s.closed then (.changed, s.finish (.failed r .closed))
      else if nameBound ≤ s.next r.direction then
        (.changed, s.finish (.failed r .exhausted))
      else if s.limit r.direction ≤ s.next r.direction then (.quiet, s)
      else (.changed, (s.advanceName r.direction).finish
        (.opened r ⟨s.epoch, s.name r.direction⟩))

def Opening.close (s : Opening) : Opening := { s with closed := true }

def Opening.take (s : Opening) : Option OpenNotice × Opening :=
  (s.notice, { s with notice := none })

theorem Opening.name_valid {s : Opening} {dir : Direction}
    (space : s.next dir < nameBound) : s.name dir < streamBound := by
  unfold Opening.name nameBound streamBound at *
  split <;> split <;> omega

theorem Opening.name_kind (s : Opening) (dir : Direction) :
    s.name dir % 4 = (if s.server then 1 else 0) + (if dir = .uni then 2 else 0) := by
  unfold Opening.name
  split <;> split <;> omega

theorem Opening.request_bounded {s : Opening} (hs : s.Bounded) (r : OpenRequest) :
    (s.request r).2.Bounded := by
  unfold Opening.request
  split <;> try exact hs
  split <;> try exact hs
  split <;> try exact hs
  split <;> try exact hs
  split <;> try exact hs
  rename_i free
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, Or.inr ?_⟩
  simpa using free

theorem Opening.credit_bounded {s : Opening} (hs : s.Bounded) (dir : Direction) (n : Nat) :
    (s.credit dir n).2.Bounded := by
  unfold Opening.credit
  split <;> try exact hs
  split <;> try exact hs
  cases dir <;> simp_all [Opening.Bounded]

theorem Opening.finish_bounded {s : Opening} (hs : s.Bounded) (n : OpenNotice) :
    (s.finish n).Bounded := ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, Or.inl rfl⟩

theorem Opening.advanceName_bounded {s : Opening} (hs : s.Bounded) (dir : Direction)
    (space : s.next dir < nameBound) : (s.advanceName dir).Bounded := by
  cases dir <;> simp_all [Opening.Bounded, Opening.advanceName, Opening.next] <;> omega

theorem Opening.complete_bounded {s : Opening} (hs : s.Bounded) :
    s.complete.2.Bounded := by
  unfold Opening.complete
  split <;> try exact hs
  split <;> try exact hs
  split <;> try exact Opening.finish_bounded hs _
  split <;> try exact Opening.finish_bounded hs _
  split <;> try exact hs
  apply Opening.finish_bounded
  apply Opening.advanceName_bounded hs
  omega

theorem Opening.close_bounded {s : Opening} (hs : s.Bounded) : s.close.Bounded := hs

theorem Opening.take_bounded {s : Opening} (hs : s.Bounded) : s.take.2.Bounded :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, Or.inr rfl⟩

/-- An actual new completion names the retained request and consumes genuine
peer name credit. An already queued notice is not a second completion. -/
theorem Opening.completed {s next : Opening} {r : OpenRequest} {key : Key}
    (changed : s.complete = (.changed, next))
    (notice : next.notice = some (.opened r key)) :
    s.pending = some r ∧ key = ⟨s.epoch, s.name r.direction⟩ ∧
    s.next r.direction < s.limit r.direction ∧ s.next r.direction < nameBound := by
  unfold Opening.complete at changed
  split at changed
  · cases (Prod.mk.inj changed).1
  split at changed
  · cases (Prod.mk.inj changed).1
  rename_i pendingRequest pending
  split at changed
  · cases changed
    cases notice
  split at changed
  · cases changed
    cases notice
  split at changed
  · cases (Prod.mk.inj changed).1
  cases changed
  simp only [Opening.finish, Option.some.injEq, OpenNotice.opened.injEq] at notice
  rcases notice with ⟨rfl, rfl⟩
  exact ⟨pending, rfl, by omega, by omega⟩

theorem Opening.request_keeps_names (s : Opening) (r : OpenRequest) :
    (s.request r).2.nextBidi = s.nextBidi ∧ (s.request r).2.nextUni = s.nextUni := by
  unfold Opening.request
  split <;> try exact ⟨rfl, rfl⟩
  split <;> try exact ⟨rfl, rfl⟩
  split <;> try exact ⟨rfl, rfl⟩
  split <;> try exact ⟨rfl, rfl⟩
  split <;> exact ⟨rfl, rfl⟩

namespace Opening

inductive Action where
  | request (value : OpenRequest)
  | credit (direction : Direction) (maximum : Nat)
  | complete | close | take
  deriving DecidableEq, Repr

inductive Observation where
  | step (answer : OpenAnswer)
  | taken (notice : Option OpenNotice)
  deriving DecidableEq, Repr

def call (s : Opening) : Action → Observation × Opening
  | .request r => let result := s.request r; (.step result.1, result.2)
  | .credit dir maximum => let result := s.credit dir maximum; (.step result.1, result.2)
  | .complete => let result := s.complete; (.step result.1, result.2)
  | .close => (.step (if s.closed then .quiet else .changed), s.close)
  | .take => let result := s.take; (.taken result.1, result.2)

def initial (server : Bool) : Opening := { server, epoch := 0 }

theorem initial_bounded (server : Bool) : (initial server).Bounded := by
  simp [initial, Bounded]

theorem call_bounded {s : Opening} (hs : s.Bounded) (a : Action) : (call s a).2.Bounded := by
  cases a with
  | request r => exact request_bounded hs r
  | credit dir n => exact credit_bounded hs dir n
  | complete => exact complete_bounded hs
  | close => exact close_bounded hs
  | take => exact take_bounded hs

def run (s : Opening) : List Action → Opening
  | [] => s
  | a :: rest => run (call s a).2 rest

theorem run_bounded {s : Opening} (hs : s.Bounded) (actions : List Action) :
    (run s actions).Bounded := by
  induction actions generalizing s with
  | nil => exact hs
  | cons a rest ih => exact ih (call_bounded hs a)

structure Implementation (σ : Type) where
  start : Bool → σ
  call : σ → Action → Observation × σ
  view : σ → Opening

structure Obligations {σ : Type} (i : Implementation σ) : Prop where
  start : ∀ server, i.view (i.start server) = initial server
  call : ∀ state action,
    let result := call (i.view state) action
    let observed := i.call state action
    observed.1 = result.1 ∧ i.view observed.2 = result.2

def reference : Implementation Opening where
  start := initial
  call := call
  view := id

theorem reference_meets : Obligations reference := ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

end Opening

/-- The provider has two fixed slots. Routing is by the request's direction;
an unused counter in the other slot cannot allocate a name in this direction. -/
structure OpeningPair where
  bidi : Opening
  uni : Opening
  deriving DecidableEq, Repr

namespace OpeningPair

def initial (server : Bool) : OpeningPair :=
  ⟨Opening.initial server, Opening.initial server⟩

def get (s : OpeningPair) : Direction → Opening
  | .bidi => s.bidi
  | .uni => s.uni

def put (s : OpeningPair) (dir : Direction) (value : Opening) : OpeningPair :=
  match dir with
  | .bidi => { s with bidi := value }
  | .uni => { s with uni := value }

def Bounded (s : OpeningPair) : Prop := s.bidi.Bounded ∧ s.uni.Bounded

inductive Action where
  | request (value : OpenRequest)
  | credit (direction : Direction) (maximum : Nat)
  | complete (direction : Direction)
  | take (direction : Direction)
  | close
  deriving DecidableEq, Repr

def routed (s : OpeningPair) (dir : Direction) (a : Opening.Action) :
    Opening.Observation × OpeningPair :=
  let result := Opening.call (s.get dir) a
  (result.1, s.put dir result.2)

def call (s : OpeningPair) : Action → Opening.Observation × OpeningPair
  | .request request => routed s request.direction (.request request)
  | .credit dir maximum => routed s dir (.credit dir maximum)
  | .complete dir => routed s dir .complete
  | .take dir => routed s dir .take
  | .close => (.step (if s.bidi.closed && s.uni.closed then .quiet else .changed),
      ⟨s.bidi.close, s.uni.close⟩)

theorem initial_bounded (server : Bool) : (initial server).Bounded :=
  ⟨Opening.initial_bounded server, Opening.initial_bounded server⟩

theorem routed_bounded {s : OpeningPair} (hs : s.Bounded) (dir : Direction)
    (a : Opening.Action) : (routed s dir a).2.Bounded := by
  cases dir with
  | bidi => exact ⟨Opening.call_bounded hs.1 a, hs.2⟩
  | uni => exact ⟨hs.1, Opening.call_bounded hs.2 a⟩

theorem call_bounded {s : OpeningPair} (hs : s.Bounded) (a : Action) :
    (call s a).2.Bounded := by
  cases a with
  | request r => exact routed_bounded hs _ _
  | credit dir n => exact routed_bounded hs _ _
  | complete dir => exact routed_bounded hs _ _
  | take dir => exact routed_bounded hs _ _
  | close => exact ⟨Opening.close_bounded hs.1, Opening.close_bounded hs.2⟩

def run (s : OpeningPair) : List Action → OpeningPair
  | [] => s
  | a :: rest => run (call s a).2 rest

theorem run_bounded {s : OpeningPair} (hs : s.Bounded) (actions : List Action) :
    (run s actions).Bounded := by
  induction actions generalizing s with
  | nil => exact hs
  | cons a rest ih => exact ih (call_bounded hs a)

/-- Neither observation nor resulting bidi state depends on the uni slot. -/
theorem bidi_independent (bidi first second : Opening) (a : Opening.Action) :
    (routed ⟨bidi, first⟩ .bidi a).1 = (routed ⟨bidi, second⟩ .bidi a).1 ∧
    (routed ⟨bidi, first⟩ .bidi a).2.bidi =
      (routed ⟨bidi, second⟩ .bidi a).2.bidi := ⟨rfl, rfl⟩

structure Implementation (σ : Type) where
  start : Bool → σ
  call : σ → Action → Opening.Observation × σ
  view : σ → OpeningPair

structure Obligations {σ : Type} (i : Implementation σ) : Prop where
  start : ∀ server, i.view (i.start server) = initial server
  call : ∀ state action,
    let result := call (i.view state) action
    let observed := i.call state action
    observed.1 = result.1 ∧ i.view observed.2 = result.2

def reference : Implementation OpeningPair where
  start := initial
  call := call
  view := id

theorem reference_meets : Obligations reference := ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

end OpeningPair

namespace OpeningExamples

def start : Opening := { server := false, epoch := 0, limitUni := 1 }
def control : OpenRequest := ⟨0, 0, .uni⟩
def encoder : OpenRequest := ⟨0, 1, .uni⟩
def pending : Opening := { start with pending := some control }
def opened : Opening := { start with nextUni := 1, notice := some (.opened control ⟨0, 2⟩) }
def waiting : Opening := { opened with notice := none, pending := some encoder }

example : start.request control = (.changed, pending) := by decide
example : pending.complete = (.changed, opened) := by decide
example : opened.request encoder = (.blocked, opened) := by decide
example : opened.take = (some (.opened control ⟨0, 2⟩), { opened with notice := none }) := rfl
example : waiting.complete = (.quiet, waiting) := by decide
example : (waiting.credit .uni 2).2.complete =
    (.changed, { waiting with
      nextUni := 2
      limitUni := 2
      pending := none
      notice := some (.opened encoder ⟨0, 6⟩) }) := by decide
example : waiting.close.complete =
    (.changed, { waiting.close with pending := none, notice := some (.failed encoder .closed) }) := by decide
example : (start.request ⟨1, 0, .uni⟩).1 = .refused .stale := by decide
example : (start.credit .uni (nameBound + 1)).1 = .refused .invalid := by decide
example : ({ waiting with nextUni := nameBound, limitUni := nameBound }).complete.2.notice =
    some (.failed encoder .exhausted) := by decide

def schedule : List Opening.Action :=
  [.credit .uni 1, .request control, .complete, .take,
    .request encoder, .complete, .credit .uni 2, .complete, .take]

example : (Opening.run (Opening.initial false) schedule).nextUni = 2 ∧
    (Opening.run (Opening.initial false) schedule).pending = none ∧
    (Opening.run (Opening.initial false) schedule).notice = none := by decide

end OpeningExamples

namespace OpeningPairExamples

def waiting : OpeningPair :=
  ⟨{ server := false, epoch := 0, limitBidi := 1 },
    { server := false, epoch := 0, nextUni := 1, limitUni := 1,
      pending := some ⟨0, 1, .uni⟩ }⟩

def request : OpenRequest := ⟨0, 3, .bidi⟩
def allocated := OpeningPair.run waiting [.request request, .complete .bidi]

example : (OpeningPair.call waiting (.complete .uni)).1 = .step .quiet := by decide
example : allocated.bidi.notice = some (.opened request ⟨0, 0⟩) ∧
    allocated.uni = waiting.uni := by decide
example : (OpeningPair.call allocated (.request ⟨0, 4, .bidi⟩)).1 =
    .step .blocked := by decide
example : (OpeningPair.run allocated [.close, .complete .uni]).uni.notice =
    some (.failed ⟨0, 1, .uni⟩ .closed) := by decide
example : (OpeningPair.call waiting (.request ⟨0, counterBound, .bidi⟩)).1 =
    .step (.refused .invalid) := by decide

end OpeningPairExamples

#print axioms Opening.complete_bounded
#print axioms Opening.name_valid
#print axioms Opening.run_bounded
#print axioms Opening.completed
#print axioms Opening.reference_meets
#print axioms OpeningPair.run_bounded
#print axioms OpeningPair.bidi_independent
#print axioms OpeningPair.reference_meets

end Http3Stream
