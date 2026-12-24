import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceStartReached

/-! # A datagram ends once, at every state of every trace

The field `once` of `DatagramsRead` (Acceptance/Datagrams.lean), which is `Crossed.datagrams` of the whole-stack
statement: the numbers of the datagrams that ended are all different. Here it is said of the running stack: for
a network the public constructor made and every trace of public calls from it, every state of the trace is
reached at a model, and the records of every model it is reached at (`RecordsOf`) have the field.

Nothing is chosen: the ends of the records are the model's own (`RecordsOf.ended`), and the model's ledger
has each number once (`UdpLedger.once`).

NOT here: the other two fields of `DatagramsRead`, `ends` and `apart`. So `Crossed.datagrams` is not proved. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The field for the records of a model the state is reached at. -/
theorem datagrams_once_reached {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) : (r.ended.map Prod.fst).Nodup := by
  obtain ⟨_, ledger, _⟩ := reached.udp.ledger
  rw [records.ended, List.map_map]
  exact ledger.once

/-- The state is reached at a model, and the records of every model it is reached at have the field. -/
def DatagramsOnceAt (state : p.State) : Prop :=
  (∃ m, PublicReached p state m) ∧
    ∀ (m : PublicModel p) (n : Nat) (r : Records), PublicReached p state m → RecordsOf n m r →
      (r.ended.map Prod.fst).Nodup

/-- `DatagramsOnceAt` before every call of the trace and after its last. -/
def DatagramsOnceFrom : {before after : p.State} → PublicTrace p before after → Prop
  | before, _, .nil _ => DatagramsOnceAt before
  | before, _, .cons _ rest => DatagramsOnceAt before ∧ DatagramsOnceFrom rest

theorem datagrams_once_from {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → DatagramsOnceFrom calls := by
  induction calls with
  | nil state =>
    intro m reached
    exact ⟨⟨m, reached⟩, fun _ _ _ at_ records => datagrams_once_reached at_ records⟩
  | cons call rest ih =>
    intro m reached
    obtain ⟨next, seen, -, there⟩ := public_call_steps call reached
    exact ⟨⟨⟨m, reached⟩, fun _ _ _ at_ records => datagrams_once_reached at_ records⟩, ih there⟩

/-- **A datagram ends once, in the running stack.** A network the public constructor made, any trace of
public calls from it: at every state of the trace, no number stands twice among the ended datagrams. -/
theorem datagrams_once_run {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) : DatagramsOnceFrom calls := by
  obtain ⟨m, -, reached⟩ := public_net_constructed_reached start
  exact datagrams_once_from calls reached

#print axioms datagrams_once_reached
#print axioms datagrams_once_run

end StackAcceptJoin
