import SshTrace.Companion
import SshObserved

/-! A captured key exchange against the Observed layer (`Ssh.Observed`):
`TraceConforms` with the server's identification line read under the
allowed relaxations. Everything else (the client's line, framing, the
messages, the method) is checked as `TraceConforms` checks it.
`traceObserved_nil` shows that with no relaxation it is `TraceConforms`, and
`least_of_rejected` that a trace `TraceConforms` rejects is accepted only by
lists that allow `softwareVersionMinus`. -/

namespace SshTrace
open Ssh Ssh.Observed

def ServerGreetingObserved (allowed : List Relaxation) (wire : Bytes) : Prop :=
  match Ssh.Observed.recvServerIdent allowed .strict wire with
  | .ok ([], i, []) => Ssh.Observed.ServerGreetingSendValid allowed [] i wire
  | _ => False

def ConformsObserved (allowed : List Relaxation) (c : Capture) : Prop :=
  ClientGreeting c.clientIdent ∧ ServerGreetingObserved allowed c.serverIdent ∧
  FramesConform 0 0 c.packets ∧
  match messages c.packets with
  | .ok ms => Exchange ms ∧ windows ms
  | .error _ => False

def CompanionObserved (allowed : List Relaxation) (c : Capture) : Prop :=
  ClientGreeting c.clientIdent ∧ ServerGreetingObserved allowed c.serverIdent ∧
  FramesConform 0 0 c.packets ∧
  match otherMessages c.packets with
  | .ok ms => CompanionExchange ms ∧ windows ms
  | .error _ => False

/-- `TraceConforms` with the observed server identification line. -/
def TraceObserved (allowed : List Relaxation) (c : Capture) : Prop :=
  ConformsObserved allowed c ∨ CompanionObserved allowed c

theorem serverGreetingObserved_nil (wire : Bytes) :
    ServerGreetingObserved [] wire ↔ ServerGreeting wire := by
  unfold ServerGreetingObserved ServerGreeting
  rw [Ssh.Observed.recvServerIdent_nil]
  generalize Ssh.recvServerIdent .strict wire = result
  rcases result with e | ⟨pre, i, rest⟩
  · exact Iff.rfl
  · rcases pre with _ | ⟨l, pre⟩ <;> rcases rest with _ | ⟨b, rest⟩
    · exact serverGreetingSendValid_nil [] i wire
    all_goals exact Iff.rfl

theorem traceObserved_nil (c : Capture) : TraceObserved [] c ↔ TraceConforms c := by
  unfold TraceObserved ConformsObserved CompanionObserved TraceConforms Conforms CompanionConforms
  rw [serverGreetingObserved_nil]
  exact Iff.rfl

/-- The relation depends on the allowed list only through `softwareChar`. -/
theorem traceObserved_congr {a b : List Relaxation} (h : softwareChar a = softwareChar b)
    (c : Capture) : TraceObserved a c ↔ TraceObserved b c := by
  simp only [TraceObserved, ConformsObserved, CompanionObserved, ServerGreetingObserved,
    Ssh.Observed.recvServerIdent, Ssh.Observed.ServerGreetingSendValid, Ssh.Observed.SendValid, h]

/-- A trace `TraceConforms` rejects is accepted only with
`softwareVersionMinus`: without it the relation is `TraceConforms`. -/
theorem least_of_rejected {c : Capture} (h : ¬ TraceConforms c) :
    ∀ allowed, TraceObserved allowed c → ∀ r ∈ Relaxation.all, r ∈ allowed := by
  intro allowed ho r _
  cases r
  refine Classical.byContradiction fun hn => h ?_
  exact (traceObserved_nil c).mp ((traceObserved_congr (softwareChar_eq_nil hn) c).mp ho)

/-! ### Deciding it -/

private instance forSomeObserved {α : Type} (x : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ y, x = some y → P y) :=
  match x with
  | none => isTrue (fun _ h => by cases h)
  | some y =>
    if h : P y then isTrue (fun _ hy => by cases hy; exact h)
    else isFalse (fun h' => h (h' y rfl))

private instance (allowed : List Relaxation) (i : Ident) :
    Decidable (Ssh.Observed.SendValid allowed i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ (∀ c, i.comments = some c → _) ∧ _))

private instance (allowed : List Relaxation) (i : Ident) (wire : Bytes) :
    Decidable (Ssh.Observed.ServerGreetingSendValid allowed [] i wire) :=
  inferInstanceAs (Decidable (
    (Ssh.Observed.SendValid allowed i ∧
      (∀ l ∈ ([] : List (Bytes × Bool)), ¬ startsWithSSH l.1 ∧ ¬ l.1.contains 10) ∧
      wire = identLine i) ∨
    (i.proto = nm "1.99" ∧ i.software.all (softwareChar allowed) = true ∧
      (∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 10) ∧
      ([] : List (Bytes × Bool)) = [] ∧
      (wire = identLine i ∨ wire = identBody i ++ [10]) ∧ wire.length ≤ 255)))

instance (allowed : List Relaxation) (wire : Bytes) :
    Decidable (ServerGreetingObserved allowed wire) := by
  unfold ServerGreetingObserved
  generalize Ssh.Observed.recvServerIdent allowed .strict wire = result
  split <;> infer_instance

instance (allowed : List Relaxation) (c : Capture) : Decidable (ConformsObserved allowed c) := by
  have hm : Decidable (match messages c.packets with
      | .ok ms => Exchange ms ∧ windows ms
      | .error _ => False) := by
    generalize messages c.packets = result
    cases result <;> infer_instance
  exact inferInstanceAs (Decidable
    (ClientGreeting c.clientIdent ∧ ServerGreetingObserved allowed c.serverIdent ∧
      FramesConform 0 0 c.packets ∧
      match messages c.packets with
      | .ok ms => Exchange ms ∧ windows ms
      | .error _ => False))

instance (allowed : List Relaxation) (c : Capture) : Decidable (CompanionObserved allowed c) := by
  have hm : Decidable (match otherMessages c.packets with
      | .ok ms => CompanionExchange ms ∧ windows ms
      | .error _ => False) := by
    generalize otherMessages c.packets = result
    cases result <;> infer_instance
  exact inferInstanceAs (Decidable
    (ClientGreeting c.clientIdent ∧ ServerGreetingObserved allowed c.serverIdent ∧
      FramesConform 0 0 c.packets ∧
      match otherMessages c.packets with
      | .ok ms => CompanionExchange ms ∧ windows ms
      | .error _ => False))

instance (allowed : List Relaxation) (c : Capture) : Decidable (TraceObserved allowed c) := by
  unfold TraceObserved
  infer_instance

end SshTrace
