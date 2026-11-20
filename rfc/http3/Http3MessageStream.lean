import Http3Message

/-!
Live HTTP message summaries. RFC 9114 sections 4.1, 4.1.2 and 4.2.2;
RFC 9110 sections 6.4.1 and 8.6.

Section decisions are cached before emission. DATA updates a bounded count and
tests cached flags. It does not reparse fields. A Content-Length exceeding the
count domain has an explicit class. Its decimal source remains a field span;
the live counter never stores that arbitrary mathematical integer. HEAD and
304 representation checks happen on the header section, independently of the
content counter. The body's bytes belong only to the caller and ghost trace.
-/

namespace Http3Spec.MessageStream

open HttpSemantics

/-- No declared length, a representable exact length, an unrepresentable valid
length, or invalid syntax. Oversized valid numerals never become invalid. -/
inductive Length where
  | absent | exact (value : Nat) | larger | invalid
  deriving DecidableEq, Repr

def classify (bound : Nat) : ContentLength → Length
  | .absent => .absent
  | .value value | .repeated value => if value ≤ bound then .exact value else .larger
  | .invalid => .invalid

def Length.bounded (bound : Nat) : Length → Prop
  | .exact value => value ≤ bound
  | _ => True

theorem classify_bounded (bound : Nat) (value : ContentLength) : (classify bound value).bounded bound := by
  cases value with
  | absent | invalid => trivial
  | value n | repeated n =>
    change (if n ≤ bound then Length.exact n else Length.larger).bounded bound
    split
    · assumption
    · trivial

def Length.complete (length : Length) (count : Nat) : Bool :=
  match length with
  | .absent => true
  | .exact expected => count == expected
  | .larger | .invalid => false

def Length.prefix (length : Length) (count : Nat) : Bool :=
  match length with
  | .absent | .larger => true
  | .exact expected => count ≤ expected
  | .invalid => false

theorem classify_complete (bound count : Nat) (fits : count ≤ bound) (length : ContentLength) :
    (classify bound length).complete count =
      (match length with | .absent => true | .value n | .repeated n => count == n | .invalid => false) := by
  cases length with
  | absent | invalid => rfl
  | value n | repeated n =>
    change (if n ≤ bound then Length.exact n else Length.larger).complete count = (count == n)
    split
    · rfl
    · change false = (count == n)
      have different : count ≠ n := by omega
      exact (beq_eq_false_iff_ne.mpr different).symm

/-- Fixed-width live metadata, apart from the caller-owned field spans. -/
structure SendCache where
  zero : Bool
  positive : Bool
  length : Length
  deriving DecidableEq, Repr

def sendCache (bound : Nat) (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (headers trailers : List HttpSemantics.Field) : SendCache :=
  { zero := Message.structuralCheck ctx kind representation headers 0 trailers
    positive := Message.structuralCheck ctx kind representation headers 1 trailers
    length := if lengthApplies kind then
      match contentLength .http3 headers with
      | .value n => classify bound (.value n)
      | _ => .absent
      else .absent }

def SendCache.permits (cache : SendCache) (count : Nat) : Bool :=
  (if count = 0 then cache.zero else cache.positive) && cache.length.prefix count

def SendCache.complete (cache : SendCache) (count : Nat) : Bool :=
  (if count = 0 then cache.zero else cache.positive) && cache.length.complete count

theorem structural_count_class (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (headers trailers : List HttpSemantics.Field) (count : Nat) :
    Message.structuralCheck ctx kind representation headers count trailers =
      if count = 0 then Message.structuralCheck ctx kind representation headers 0 trailers
      else Message.structuralCheck ctx kind representation headers 1 trailers := by
  by_cases zero : count = 0
  · simp [zero]
  · have positive : (count == 0) = false := beq_eq_false_iff_ne.mpr zero
    cases kind <;> simp [Message.structuralCheck, Message.contentCheck, Message.methodCheck, zero, positive]

theorem sendCache_length_complete (bound count : Nat) (fits : count ≤ bound) (ctx : SendContext)
    (kind : MessageKind) (representation : Option Nat) (headers trailers : List HttpSemantics.Field) :
    (sendCache bound ctx kind representation headers trailers).length.complete count =
      Message.countCheck kind headers count := by
  unfold sendCache Message.countCheck
  cases lengthApplies kind <;> simp only [Bool.false_eq_true, ite_false, Bool.not_false,
    Bool.not_true, Bool.true_or, Bool.false_or, ite_true]
  · rfl
  · cases contentLength .http3 headers with
    | absent | invalid | repeated _ => rfl
    | value n => exact classify_complete bound count fits (.value n)

theorem sendCache_complete (bound count : Nat) (fits : count ≤ bound) (ctx : SendContext)
    (kind : MessageKind) (representation : Option Nat) (headers trailers : List HttpSemantics.Field) :
    (sendCache bound ctx kind representation headers trailers).complete count =
      Message.sendCheck ctx kind representation headers count trailers := by
  unfold SendCache.complete
  rw [sendCache_length_complete bound count fits, Message.sendCheck, structural_count_class]
  rfl

theorem sendCache_bounded (bound : Nat) (ctx : SendContext) (kind : MessageKind)
    (representation : Option Nat) (headers trailers : List HttpSemantics.Field) :
    (sendCache bound ctx kind representation headers trailers).length.bounded bound := by
  unfold sendCache
  split
  · cases contentLength .http3 headers with
    | absent | invalid | repeated _ => trivial
    | value n => exact classify_bounded bound (.value n)
  · trivial

/-- Trusted sender API storage, not a receive limit advertised to the peer.
Capacity refusal leaves the world submission unconsumed. RFC 9114 section
4.2.2 limits each peer field section separately; it does not authorize applying
this combined local header and trailer budget to incoming fields. -/
structure Limits where
  fieldBytes : Nat
  fieldRows : Nat
  deriving DecidableEq, Repr

def fieldsFit (limits : Limits) (headers trailers : List Qpack.FieldLine) : Bool :=
  Fields.byteSize headers + Fields.byteSize trailers ≤ limits.fieldBytes &&
    headers.length + trailers.length ≤ limits.fieldRows

inductive Phase where
  | initial | content | trailers | finished
  deriving DecidableEq, Repr

structure Sender where
  phase : Phase := .initial
  headers : List Qpack.FieldLine := []
  trailers : List Qpack.FieldLine := []
  count : Nat := 0
  cache : SendCache := ⟨false, false, .absent⟩
  deriving DecidableEq, Repr

inductive Refusal where
  | sequence | malformed | capacity | counterExhausted | incomplete
  deriving DecidableEq, Repr

inductive Input where
  | headers (fields : List Qpack.FieldLine)
  | data (bytes : Bytes)
  | finish
  deriving DecidableEq, Repr

inductive Output where
  | headers (fields : List Qpack.FieldLine)
  | data (bytes : Bytes)
  | finish
  deriving DecidableEq, Repr

inductive Result where
  | refused (reason : Refusal)
  | emitted (output : Output)
  deriving DecidableEq, Repr

/-- Sender refusal retains the entire input at the caller. There is no output
on refusal. The enclosing engine reserves its output ownership before invoking
an accepted step. This pure message component has no hidden output queue. -/
def send (limits : Limits) (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (state : Sender) : Input → Result × Sender
  | .headers fields =>
    match state.phase with
    | .initial =>
      if !fieldsFit limits fields [] then (.refused .capacity, state)
      else
        let cache := sendCache varintMax ctx kind representation (Fields.projectFields fields) []
        if !cache.zero then (.refused .malformed, state)
        else (.emitted (.headers fields), ⟨.content, fields, [], 0, cache⟩)
    | .content =>
      if !fieldsFit limits state.headers fields then (.refused .capacity, state)
      else
        let cache := sendCache varintMax ctx kind representation
          (Fields.projectFields state.headers) (Fields.projectFields fields)
        if !cache.complete state.count then (.refused .malformed, state)
        else (.emitted (.headers fields), { state with phase := .trailers, trailers := fields, cache })
    | _ => (.refused .sequence, state)
  | .data bytes =>
    if state.phase ≠ .content then (.refused .sequence, state)
    else if varintMax - state.count < bytes.length then (.refused .counterExhausted, state)
    else
      let count := state.count + bytes.length
      if !state.cache.permits count then (.refused .malformed, state)
      else (.emitted (.data bytes), { state with count })
  | .finish =>
    if state.phase ≠ .content ∧ state.phase ≠ .trailers then (.refused .sequence, state)
    else if !state.cache.complete state.count then (.refused .incomplete, state)
    else (.emitted .finish, { state with phase := .finished })

def Sender.Bounded (limits : Limits) (state : Sender) : Prop :=
  fieldsFit limits state.headers state.trailers = true ∧ state.count ≤ varintMax ∧
    state.cache.length.bounded varintMax

def Sender.Cached (ctx : SendContext) (kind : MessageKind) (representation : Option Nat) (state : Sender) : Prop :=
  state.phase ≠ .initial → state.cache = sendCache varintMax ctx kind representation
    (Fields.projectFields state.headers) (Fields.projectFields state.trailers)

def Sender.Complete (state : Sender) : Prop :=
  state.phase = .finished → state.cache.complete state.count = true

theorem initial_bounded (limits : Limits) : ({} : Sender).Bounded limits := by
  simp [Sender.Bounded, fieldsFit, Fields.byteSize, varintMax, Length.bounded]

theorem initial_cached (ctx : SendContext) (kind : MessageKind) (representation : Option Nat) :
    ({} : Sender).Cached ctx kind representation := by
  intro impossible
  exact False.elim (impossible rfl)

theorem initial_complete : ({} : Sender).Complete := by
  intro impossible
  cases impossible

theorem send_refused (limits : Limits) (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (state : Sender) (input : Input) (reason : Refusal)
    (refused : (send limits ctx kind representation state input).1 = .refused reason) :
    (send limits ctx kind representation state input).2 = state := by
  cases input <;> cases phase : state.phase <;> simp only [send, phase] at refused ⊢
  all_goals split_ifs at refused ⊢ <;> simp_all

theorem send_bounded (limits : Limits) (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (state : Sender) (bounded : state.Bounded limits) (input : Input) :
    (send limits ctx kind representation state input).2.Bounded limits := by
  cases input with
  | headers fields =>
    simp only [send]
    split <;> try exact bounded
    all_goals
      split <;> try exact bounded
      split <;> try exact bounded
    · refine ⟨?_, by change 0 ≤ varintMax; omega, sendCache_bounded _ _ _ _ _ _⟩
      simpa using (by assumption : ¬ (!fieldsFit limits fields []) = true)
    · refine ⟨?_, bounded.2.1, sendCache_bounded _ _ _ _ _ _⟩
      simpa using (by assumption : ¬ (!fieldsFit limits state.headers fields) = true)
  | data bytes =>
    simp only [send]
    split <;> try exact bounded
    split <;> try exact bounded
    split <;> try exact bounded
    exact ⟨bounded.1, by change state.count + bytes.length ≤ varintMax; have := bounded.2.1; omega, bounded.2.2⟩
  | finish =>
    simp only [send]
    split <;> try exact bounded
    split <;> exact bounded

/-- Accepted content advances exactly its byte count. Chunk boundaries do
not change the fields or cached semantic decisions. -/
theorem sent_initial_headers (limits : Limits) (ctx : SendContext) (kind : MessageKind)
    (representation : Option Nat) (fields : List Qpack.FieldLine)
    (accepted : (send limits ctx kind representation {} (.headers fields)).1 = .emitted (.headers fields)) :
    (send limits ctx kind representation {} (.headers fields)).2 =
      ⟨.content, fields, [], 0, sendCache varintMax ctx kind representation (Fields.projectFields fields) []⟩ := by
  simp only [send] at accepted ⊢
  split
  · simp_all
  · split <;> simp_all

theorem sent_data (limits : Limits) (ctx : SendContext) (kind : MessageKind)
    (representation : Option Nat) (state : Sender) (bytes : Bytes)
    (accepted : (send limits ctx kind representation state (.data bytes)).1 = .emitted (.data bytes)) :
    (send limits ctx kind representation state (.data bytes)).2 =
      { state with count := state.count + bytes.length } := by
  simp only [send] at accepted ⊢
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

theorem sent_finish (limits : Limits) (ctx : SendContext) (kind : MessageKind)
    (representation : Option Nat) (state : Sender)
    (accepted : (send limits ctx kind representation state .finish).1 = .emitted .finish) :
    (send limits ctx kind representation state .finish).2 = { state with phase := .finished } := by
  simp only [send] at accepted ⊢
  split
  · simp_all
  · split <;> simp_all

theorem send_cached (limits : Limits) (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (state : Sender) (cached : state.Cached ctx kind representation) (input : Input) :
    (send limits ctx kind representation state input).2.Cached ctx kind representation := by
  cases input <;> simp only [send]
  all_goals repeat first | split | exact cached | (intro _; rfl)
  all_goals
    intro _
    apply cached
    intro initial
    simp_all

theorem send_complete (limits : Limits) (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (state : Sender) (complete : state.Complete) (input : Input) :
    (send limits ctx kind representation state input).2.Complete := by
  cases input <;> cases phase : state.phase <;> simp only [send, phase]
  all_goals first | (split_ifs <;> simp_all [Sender.Complete]) | exact complete

/-- An arbitrary call schedule is proof history; Sender contains no body log. -/
def run (limits : Limits) (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (state : Sender) : List Input → Sender
  | [] => state
  | input :: rest => run limits ctx kind representation (send limits ctx kind representation state input).2 rest

theorem run_invariants (limits : Limits) (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (state : Sender) (bounded : state.Bounded limits) (cached : state.Cached ctx kind representation)
    (complete : state.Complete) (inputs : List Input) :
    let final := run limits ctx kind representation state inputs
    final.Bounded limits ∧ final.Cached ctx kind representation ∧ final.Complete := by
  induction inputs generalizing state with
  | nil => exact ⟨bounded, cached, complete⟩
  | cons input rest ih =>
    exact ih _ (send_bounded _ _ _ _ _ bounded _) (send_cached _ _ _ _ _ cached _)
      (send_complete _ _ _ _ _ complete _)

/-- Completion is checked against the actual shared message predicate. The
body is a ghost witness supplied by the writer trace, not retained by Sender. -/
theorem finished_message (limits : Limits) (ctx : SendContext) (kind : MessageKind)
    (representation : Option Nat) (inputs : List Input) (content : Wire.Bytes)
    (finished : (run limits ctx kind representation {} inputs).phase = .finished)
    (count : content.length = (run limits ctx kind representation {} inputs).count) :
    let final := run limits ctx kind representation {} inputs
    SentMessageValid .http3 ctx kind representation
      ⟨Fields.projectFields final.headers, content, Fields.projectFields final.trailers⟩ := by
  have invariants := run_invariants limits ctx kind representation {} (initial_bounded limits)
    (initial_cached ctx kind representation) initial_complete inputs
  apply (Message.sendCheck_meaning _ _ _ _ _ _).mp
  rw [count, ← sendCache_complete varintMax _ invariants.1.2.1]
  rw [← invariants.2.1 (by rw [finished]; decide)]
  exact invariants.2.2 finished

namespace Examples

open Message.Examples (field context)

def limits : Limits := ⟨1024, 16⟩
def headers : List Qpack.FieldLine :=
  [field ":method" "POST", field ":scheme" "https", field ":authority" "example.com",
    field ":path" "/", field "content-length" "2"]
def started : Sender := (send limits (context "POST") (.request (ascii "POST")) none {} (.headers headers)).2
def fragmented : Sender := (send limits (context "POST") (.request (ascii "POST")) none started (.data [1])).2

example : started.phase = .content ∧ started.count = 0 ∧ fragmented.count = 1 := by decide +kernel

example : (send limits (context "POST") (.request (ascii "POST")) none fragmented .finish).1 =
    .refused .incomplete := by decide +kernel

example : (send limits (context "POST") (.request (ascii "POST")) none fragmented (.data [2, 3])).1 =
    .refused .malformed := by decide +kernel

example : (run limits (context "POST") (.request (ascii "POST")) none {}
    [.headers headers, .data [1], .data [2], .finish]).phase = .finished := by decide +kernel

example : (send ⟨0, 0⟩ (context "POST") (.request (ascii "POST")) none {} (.headers headers)).1 =
    .refused .capacity := by decide +kernel

example : (send limits (context "POST") (.request (ascii "POST")) none {} (.data [1])).1 =
    .refused .sequence := by decide +kernel

example : (classify 10 (.value 11)).prefix 1 = true ∧
    (classify 10 (.value 11)).complete 1 = false := by decide

end Examples

#print axioms classify_bounded
#print axioms sendCache_complete
#print axioms sendCache_bounded
#print axioms run_invariants
#print axioms finished_message

end Http3Spec.MessageStream
