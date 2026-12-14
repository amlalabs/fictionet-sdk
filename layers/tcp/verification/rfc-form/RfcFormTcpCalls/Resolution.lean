import RfcRefines

/-! The local resolution receipt names the connection incarnation that
actually deferred a send. Reports from a failure use those waits. -/

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

/-- An event of the local IPv6 resolution callbacks. A reset has no
connection waiter. A row that is replaced or clears its marker retires
the wait for that incarnation. -/
inductive ResolutionEvent where
  | waiting (token : Nat) (record : Option Nat)
  | retired (record : Nat)
  | failed (token : Nat) (reports : List Nat)

/-- The operation observed at the lower-layer boundary, without the
connection names used to account for it inside TCP. -/
def ResolutionEvent.input : ResolutionEvent → Option (Sum Nat Nat)
  | .waiting token _ => some (.inl token)
  | .failed token _ => some (.inr token)
  | .retired _ => none

def resolutionWaitStep (before : Nat → Option Nat) :
    ResolutionEvent → Nat → Option Nat
  | .waiting token (some record) => fun nm =>
      if nm = record then some token else before nm
  | .waiting _ none => before
  | .retired record => fun nm => if nm = record then none else before nm
  | .failed token _ => fun nm =>
      if before nm = some token then none else before nm

/-- Report debts come from an earlier wait by the same incarnation on the
delivered token. A failure clears every such wait, including rows whose
reports are switched off. -/
def ResolutionEvent.valid (before : Nat → Option Nat) : ResolutionEvent → Prop
  | .waiting token _ => token ≠ 0
  | .retired _ => True
  | .failed token reports =>
      token ≠ 0 ∧ reports.Nodup ∧ ∀ nm ∈ reports, before nm = some token

/-- The resolution trace and the wait markers it describes. -/
inductive ResolutionTrace : List ResolutionEvent → (Nat → Option Nat) → Prop where
  | empty : ResolutionTrace [] (fun _ => none)
  | snoc {history : List ResolutionEvent} {before : Nat → Option Nat}
      {event : ResolutionEvent} : ResolutionTrace history before →
      event.valid before → ResolutionTrace (history ++ [event]) (resolutionWaitStep before event)

theorem ResolutionTrace.wait_recorded {history : List ResolutionEvent} {state : Nat → Option Nat}
    (trace : ResolutionTrace history state) {nm token : Nat}
    (waiting : state nm = some token) : .waiting token (some nm) ∈ history := by
  induction trace with
  | empty => cases waiting
  | @snoc history state event _ _ ih =>
    cases event with
    | waiting marker record =>
      cases record with
      | none => exact List.mem_append_left _ (ih waiting)
      | some who =>
        by_cases here : nm = who
        · subst who
          have same : marker = token := by
            simpa [resolutionWaitStep] using waiting
          subst marker
          exact List.mem_append_right _ (by simp)
        · exact List.mem_append_left _ (ih (by simpa [resolutionWaitStep, here] using waiting))
    | retired who =>
      by_cases here : nm = who
      · simp [resolutionWaitStep, here] at waiting
      · exact List.mem_append_left _ (ih (by simpa [resolutionWaitStep, here] using waiting))
    | failed notice _ =>
      by_cases here : state nm = some notice
      · simp [resolutionWaitStep, here] at waiting
      · exact List.mem_append_left _ (ih (by simpa [resolutionWaitStep, here] using waiting))

theorem ResolutionTrace.failure_reports_waited {history : List ResolutionEvent}
    {before : Nat → Option Nat} {token nm : Nat} {reports : List Nat}
    (trace : ResolutionTrace history before)
    (failed : (ResolutionEvent.failed token reports).valid before) (reported : nm ∈ reports) :
    .waiting token (some nm) ∈ history :=
  trace.wait_recorded (failed.2.2 nm reported)

end TcpProtoSpec.HostCalls
