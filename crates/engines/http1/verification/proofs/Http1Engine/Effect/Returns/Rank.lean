import Http1Engine.Effect.Http1.ReceiveData
import Http1Engine.Effect.Http1.Receive
import Http1Engine.Effect.Http1.OwnWork

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- The last unit is for returning the segment, even if it is empty. -/
def segmentLeft : Option (Held B) → Nat
  | none => 0
  | some held => Usize.max - held.at.val + 1

def carryLeft : Option fictionet_codec.parse.Span → Nat
  | none => 0
  | some span => span.end.val - span.start.val + 1

/-- Rejecting the very first octet can leave the cursor in place, but
the server then stops decoding messages. -/
def readingMessages : Read → Nat
  | .Discard | .Ended => 0
  | _ => 1

theorem messages_le (r : Read) : readingMessages r ≤ 1 := by
  cases r <;> simp [readingMessages]

theorem messages_done {r : Read} (closed : r = .Discard ∨ r = .Ended) :
    readingMessages r = 0 := by
  rcases closed with rfl | rfl <;> rfl

/-- EOF, a repeat read and finishing the message can each take a turn
without consuming input. -/
def readLeft (s : Engine) : Nat :=
  (if s.reading.settled then 0 else 8) + (if s.reading.again then 4 else 0) +
    (if s.reading.started then 2 else 0) + readingMessages s.read

open scoped Classical in
noncomputable def writeLeft (s : Engine) : Nat :=
  match s.write with
  | .Ended => 0
  | .Ready => if s.rules.owed = ok .Continue then 2 else 1
  | .Body w => if w.waiting.isSome then 2 else 1

noncomputable def rank (s : Engine) : Nat × Nat × Nat × Nat :=
  (segmentLeft s.segment, carryLeft s.carry, readLeft s, writeLeft s)

def Less (next s : Engine) : Prop :=
  Prod.Lex Nat.lt (Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)) (rank next) (rank s)

theorem less_wf : WellFounded (Less (B := B) (H := H) (K := K) (C := C) (HEAD := HEAD)
    (LINES := LINES) (PENDING := PENDING) (USER := USER) (WIRE := WIRE)) :=
  InvImage.wf rank (inferInstance : WellFoundedRelation (Nat × Nat × Nat × Nat)).wf

theorem Less.segment (lt : segmentLeft next.segment < segmentLeft s.segment) : Less next s :=
  Prod.Lex.left _ _ lt

theorem Less.carry (same : next.segment = s.segment)
    (lt : carryLeft next.carry < carryLeft s.carry) : Less next s := by
  unfold Less rank
  rw [same]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ lt)

theorem Less.read (same : segmentLeft next.segment = segmentLeft s.segment) (carry : next.carry = s.carry)
    (lt : readLeft next < readLeft s) : Less next s := by
  unfold Less rank
  rw [same, carry]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ lt))

theorem Less.write (same : next.segment = s.segment) (carry : next.carry = s.carry)
    (read : next.reading = s.reading) (mode : readingMessages next.read ≤ readingMessages s.read)
    (lt : writeLeft next < writeLeft s) : Less next s := by
  have le : readLeft next ≤ readLeft s := by
    unfold readLeft
    rw [read]
    omega
  rcases le.lt_or_eq with smaller | eq
  · exact Less.read (congrArg segmentLeft same) carry smaller
  unfold Less rank
  rw [same, carry, eq]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ lt))

end Http1EngineReturns
