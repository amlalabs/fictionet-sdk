import TlsTrace.Diagnose
import TlsObserved

/-! # The checker with named relaxations

`TlsObserved` (protocols/tls/verification/spec/TlsObserved.lean) states the
departures from RFC 8446 seen in real traffic as named relaxations of the
protocol relations; OBSERVED.md lists the implementations and traces. This
file weakens the checker's clauses the same way, so that a captured trace
that `Conforms` rejects can be shown accepted with exactly the relaxations
it needs, and with no other:
* `closeWithoutNotify` drops `CloseOk`, the checker's form of the §6.1
  closing clause of `Tls.TraceOk` (`CloseOk.wire`);
* `plaintextHandshakeAlert` allows an unprotected client alert before the
  client's Finished, beside `AlertPhaseOk`, the checker's form of the alert
  arm of `Tls.RecordKeyOk` (`TlsObserved.PlaintextHandshakeAlert`).
With no relaxation the checker relations are `Conforms` and `Aborts`
(`observedConforms_nil`, `observedAborts_nil`). -/

namespace TlsTrace
open Tls TlsObserved

/-- An unprotected client alert before the client's Finished. -/
def plaintextHandshakeAlert (prior : List Record) (r : Record) : Prop :=
  r.kind = ContentType.alert ∧ r.fromServer = false ∧ r.protected = false ∧
    ¬ senderFinished prior false

instance (rs : List Record) (r : Record) : Decidable (plaintextHandshakeAlert rs r) := by
  unfold plaintextHandshakeAlert
  infer_instance

def ObservedPhaseOk (allowed : List Relaxation) (prior : List Record) (r : Record) : Prop :=
  RecordPhaseOk prior r ∨
    (Relaxation.plaintextHandshakeAlert ∈ allowed ∧ plaintextHandshakeAlert prior r)

instance (allowed : List Relaxation) (rs : List Record) (r : Record) :
    Decidable (ObservedPhaseOk allowed rs r) := by
  unfold ObservedPhaseOk
  infer_instance

def RecordsObservedOk (allowed : List Relaxation) (prior : List Record) : List Record → Prop
  | [] => True
  | r :: rest => RecordOk prior.isEmpty r ∧ LayoutOk prior r ∧
    ObservedPhaseOk allowed prior r ∧ RecordsObservedOk allowed (prior ++ [r]) rest

instance decRecordsObservedOk (allowed : List Relaxation) (rs : List Record) :
    (xs : List Record) → Decidable (RecordsObservedOk allowed rs xs)
  | [] => isTrue trivial
  | r :: rest =>
    have := decRecordsObservedOk allowed (rs ++ [r]) rest
    inferInstanceAs (Decidable (RecordOk rs.isEmpty r ∧ LayoutOk rs r ∧
      ObservedPhaseOk allowed rs r ∧ RecordsObservedOk allowed (rs ++ [r]) rest))

/-- `Conforms` with the clauses of the relaxations in `allowed` weakened. -/
def ObservedConforms (allowed : List Relaxation) (rs : List Record) : Prop :=
  RecordsObservedOk allowed [] rs ∧ WireHistoryOk rs ∧
    (Relaxation.closeWithoutNotify ∈ allowed ∨ CloseOk rs false) ∧
    (Relaxation.closeWithoutNotify ∈ allowed ∨ CloseOk rs true) ∧ DrainedOk rs

instance (allowed : List Relaxation) (rs : List Record) : Decidable (ObservedConforms allowed rs) := by
  unfold ObservedConforms
  infer_instance

/-- `Aborts` with the clauses of the relaxations in `allowed` weakened.
`Aborts` has no closing clause, so only `plaintextHandshakeAlert` changes
it. -/
def ObservedAborts (allowed : List Relaxation) (rs : List Record) : Prop :=
  RecordsObservedOk allowed [] rs ∧ HandshakePrefixOk rs ∧ EndsInFatalAlert rs

instance (allowed : List Relaxation) (rs : List Record) : Decidable (ObservedAborts allowed rs) := by
  unfold ObservedAborts
  infer_instance

theorem recordsObservedOk_nil (prior rs : List Record) :
    RecordsObservedOk [] prior rs ↔ RecordsOk prior rs := by
  induction rs generalizing prior with
  | nil => exact Iff.rfl
  | cons r rest ih =>
    simp only [RecordsObservedOk, RecordsOk, ObservedPhaseOk, List.not_mem_nil, false_and,
      or_false, ih]

theorem observedConforms_nil (rs : List Record) : ObservedConforms [] rs ↔ Conforms rs := by
  simp only [ObservedConforms, Conforms, recordsObservedOk_nil, List.not_mem_nil, false_or]

theorem observedAborts_nil (rs : List Record) : ObservedAborts [] rs ↔ Aborts rs := by
  simp only [ObservedAborts, Aborts, recordsObservedOk_nil]

end TlsTrace
