module
public import FictionetEngineHttp1
@[expose] public section

/-! # Field-indexed parts of `connection.Rules`

Each field of `connection.Rules` is named by `RulesPart`. `RulesSameExcept S r r'`
says `r` and `r'` agree on every field not in `S`, so step and frame proofs state
which fields change and inherit equality on the rest without listing every field. -/

open Aeneas.Std fictionet_engine_http1

namespace Http1Engine.Record

inductive RulesPart where
  | rows
  | start
  | pending
  | first
  | next_number
  | errors
  | unrepeatable
  | process_limit
  | stop_requests
  | stop_processing
  | recovery_gate
  deriving DecidableEq

/-- `r` and `r'` agree on the field named by `p`. -/
def RulesPart.Same {PENDING : Usize} (p : RulesPart)
    (r r' : connection.Rules PENDING) : Prop :=
  match p with
  | .rows => r'.rows = r.rows
  | .start => r'.start = r.start
  | .pending => r'.pending = r.pending
  | .first => r'.first = r.first
  | .next_number => r'.next_number = r.next_number
  | .errors => r'.errors = r.errors
  | .unrepeatable => r'.unrepeatable = r.unrepeatable
  | .process_limit => r'.process_limit = r.process_limit
  | .stop_requests => r'.stop_requests = r.stop_requests
  | .stop_processing => r'.stop_processing = r.stop_processing
  | .recovery_gate => r'.recovery_gate = r.recovery_gate

/-- `r` and `r'` agree on every field outside `changed`. -/
def RulesSameExcept {PENDING : Usize} (changed : List RulesPart)
    (r r' : connection.Rules PENDING) : Prop :=
  ∀ p : RulesPart, p ∉ changed → p.Same r r'

theorem RulesPart.Same.refl {PENDING : Usize} (p : RulesPart)
    (r : connection.Rules PENDING) : p.Same r r := by
  cases p <;> rfl

theorem RulesPart.Same.symm {PENDING : Usize} {p : RulesPart}
    {r r' : connection.Rules PENDING} (h : p.Same r r') : p.Same r' r := by
  cases p <;> exact Eq.symm h

theorem RulesPart.Same.trans {PENDING : Usize} {p : RulesPart}
    {r r1 r2 : connection.Rules PENDING} (h1 : p.Same r r1) (h2 : p.Same r1 r2) :
    p.Same r r2 := by
  cases p <;> exact Eq.trans h2 h1

theorem RulesSameExcept.refl {PENDING : Usize} (changed : List RulesPart)
    (r : connection.Rules PENDING) : RulesSameExcept changed r r :=
  fun p _ => RulesPart.Same.refl p r

theorem RulesSameExcept.symm {PENDING : Usize} {changed : List RulesPart}
    {r r' : connection.Rules PENDING} (h : RulesSameExcept changed r r') :
    RulesSameExcept changed r' r :=
  fun p hp => (h p hp).symm

theorem RulesSameExcept.trans {PENDING : Usize} {S1 S2 : List RulesPart}
    {r r1 r2 : connection.Rules PENDING}
    (h1 : RulesSameExcept S1 r r1) (h2 : RulesSameExcept S2 r1 r2) :
    RulesSameExcept (S1 ++ S2) r r2 := fun p hp => by
  have hp1 : p ∉ S1 := fun hm => hp (List.mem_append_left S2 hm)
  have hp2 : p ∉ S2 := fun hm => hp (List.mem_append_right S1 hm)
  exact (h1 p hp1).trans (h2 p hp2)

theorem RulesSameExcept.mono {PENDING : Usize} {S1 S2 : List RulesPart}
    {r r' : connection.Rules PENDING} (hsub : ∀ p ∈ S1, p ∈ S2)
    (h : RulesSameExcept S1 r r') : RulesSameExcept S2 r r' :=
  fun p hp => h p (fun hm => hp (hsub p hm))

end Http1Engine.Record
