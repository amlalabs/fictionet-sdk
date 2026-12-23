import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceUdpTookAll
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceStartReached

/-! # `RecordsHold.udpLeft` (row 20 of the whole-stack statement) at every state of every trace

The clause is `∀ b, .offered b ∉ ordinaryIn r.udpLog`: "UDP takes every packet". Here it is said of the
running stack: for a network the public constructor made and every trace of public calls from it, every
state of the trace is reached at a model, and for every model it is reached at, the records of that
model (`RecordsOf`, whatever number of the constructor's Link events is left out) have the clause.

Nothing is chosen: the ordinary items of the records are the model's own (`UdpItemsOf.ordinary_eq`),
and the model's have no such item at any reached state (`PublicReached.udpTookAll`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The clause for the records of a model the state is reached at. -/
theorem udpLeft_reached {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) : ∀ b, .offered b ∉ ordinaryIn r.udpLog := by
  intro b
  rw [records.udpLog.ordinary_eq]
  exact not_left_of_allTaken reached.udpTookAll b

/-- The state is reached at a model, and the records of every model it is reached at have the clause. -/
def UdpLeftAt (state : p.State) : Prop :=
  (∃ m, PublicReached p state m) ∧
    ∀ (m : PublicModel p) (n : Nat) (r : Records), PublicReached p state m → RecordsOf n m r →
      ∀ b, .offered b ∉ ordinaryIn r.udpLog

/-- `UdpLeftAt` before every call of the trace and after its last. -/
def UdpLeftFrom : {before after : p.State} → PublicTrace p before after → Prop
  | before, _, .nil _ => UdpLeftAt before
  | before, _, .cons _ rest => UdpLeftAt before ∧ UdpLeftFrom rest

theorem udpLeft_from {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → UdpLeftFrom calls := by
  induction calls with
  | nil state => intro m reached; exact ⟨⟨m, reached⟩, fun _ _ _ at_ records => udpLeft_reached at_ records⟩
  | cons call rest ih =>
    intro m reached
    obtain ⟨next, seen, -, there⟩ := public_call_steps call reached
    exact ⟨⟨⟨m, reached⟩, fun _ _ _ at_ records => udpLeft_reached at_ records⟩, ih there⟩

/-- **Row 20 for the running stack.** A network the public constructor made, any trace of public calls
from it: at every state of the trace, UDP's record has no packet left alone. -/
theorem udpLeft_run {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) : UdpLeftFrom calls := by
  obtain ⟨m, -, reached⟩ := public_net_constructed_reached start
  exact udpLeft_from calls reached

#print axioms udpLeft_reached
#print axioms udpLeft_run

end StackAcceptJoin
