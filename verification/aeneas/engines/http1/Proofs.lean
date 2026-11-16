import FictionetEngines
import Spec

open Aeneas Aeneas.Std
open fictionet_engines

namespace HttpProofs

def phaseView : http1.Phase → HttpSpec.Phase
  | .Head => .head
  | .Body => .body
  | .Done => .done
  | .Tunnel => .tunnel
  | .Closed => .closed

def signalView : http1.Signal → HttpSpec.Signal
  | .Head => .head
  | .End => .endMessage
  | .Connect => .connect
  | .Close => .close

/-- Every lifecycle decision made by the translated Rust transition function
terminates normally, including refused transitions. -/
theorem transition_total (p : http1.Phase) (s : http1.Signal) :
    ∃ out, http1.transition p s = .ok out := by
  cases p <;> cases s <;> simp [http1.transition]

/-- A translated Rust lifecycle transition is accepted exactly when the
independently stated connection specification permits it. -/
theorem transition_refines (p : http1.Phase) (s : http1.Signal) (q : http1.Phase) :
    http1.transition p s = .ok (some q) ↔
      HttpSpec.ConnectionAllows (phaseView p) (signalView s) (phaseView q) := by
  cases p <;> cases s <;> cases q <;>
    simp only [http1.transition, phaseView, signalView, Result.ok.injEq,
      Option.some.injEq] <;>
    constructor <;> intro h <;>
    first | contradiction | constructor

/-- Failure of the translated engine closes both directions, releases held
input and unsent output, and exposes both the error and transport close. -/
theorem fail_closed {B : Type} {cap : Usize} (s : http1.Http1 B cap) (e : http1.Error) :
    http1.Http1.fail s e = .ok {s with
      read := .Closed, write := .Closed, held := none, wire := none,
      event := some (.Error e), close_ready := true} := by
  simp [http1.Http1.fail, http1.transition]

/-- No accepted specification head can carry both framing fields. -/
theorem ambiguous_head_rejected (h : HttpSpec.Headers)
    (transfer : h.transfer = true) (length : h.length.isSome = true) :
    HttpSpec.framing h = none := by
  simp [HttpSpec.framing, transfer, length]

/-- The RFC message specification never offers two successors for the same
state and semantic input. This does not assume parser correctness. -/
theorem message_deterministic {p q r : HttpSpec.State} {m : HttpSpec.Message}
    (left : HttpSpec.Allows p m q) (right : HttpSpec.Allows p m r) : q = r := by
  cases left <;> cases right <;> simp_all

inductive Trace : HttpSpec.State → List HttpSpec.Message → HttpSpec.State → Prop where
  | nil (s) : Trace s [] s
  | cons {p q r m ms} : HttpSpec.Allows p m q → Trace q ms r → Trace p (m :: ms) r

/-- Two semantic executions agree at every common input prefix, hence on
every message boundary in that semantic trace. -/
theorem trace_deterministic {p q r : HttpSpec.State} {ms : List HttpSpec.Message}
    (left : Trace p ms q) (right : Trace p ms r) : q = r := by
  induction left generalizing r with
  | nil => cases right; rfl
  | cons step rest ih =>
    cases right with
    | cons step' rest' =>
      have eq := message_deterministic step step'
      cases eq
      exact ih rest'

/-- Remaining obligation: instantiate this relation with the translated
byte driver, preserving the RFC semantic transition for every reachable
state. Its parser dependency did not translate in this extraction. -/
def FullRefinement (implementation : HttpSpec.State → HttpSpec.Message → Option HttpSpec.State) :
    Prop := ∀ p m q, implementation p m = some q → HttpSpec.Allows p m q

/-- Remaining smuggling obligation: two observations of the engine with the
same policy and limits agree on every accepted boundary despite arbitrary
transport segmentation. Boundaries are positions in the flattened stream.
The observer must include engine execution, not just the specification. -/
def ByteBoundaryAgreement (observe : List (List U8) → List Nat) : Prop :=
  ∀ left right, left.flatten = right.flatten → observe left = observe right

#print axioms transition_refines
#print axioms fail_closed
#print axioms ambiguous_head_rejected
#print axioms trace_deterministic

end HttpProofs
