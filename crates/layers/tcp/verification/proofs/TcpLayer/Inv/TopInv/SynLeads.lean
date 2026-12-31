import RfcFormTcpCalls
import TcpLayer.Inv.TopInv.EachAt

/-! # The SYN of a connection leaves with no reset of an ABORT owed for its pair

Those resets went to the queue of replies before it. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Message : Type} {es : List (CallsEv Message)}

/-- When a connection sends a SYN or a SYN,ACK after the log `done`, no reset of an ABORT is owed for its pair. -/
def SynLeads (done : List (CallsEv Message)) : CallsEv Message → Prop
  | .host (.conn _ ⟨ends, _, .entry (.sent tx _)⟩) => tx.seg.header.flags.syn = true →
      ∃ pair owed, ends = some pair ∧ owedState done = some owed ∧ ∀ reset ∈ owed.aborts, reset.2.pair ≠ pair
  | _ => True

/-- No connection sends a SYN in `es`, and no reply leaves. -/
def NoSyn (es : List (CallsEv Message)) : Bool :=
  es.all fun
    | .host (.conn _ ⟨_, _, .entry (.sent tx _)⟩) => !tx.seg.header.flags.syn
    | .sendReply .. => false
    | _ => true

theorem SynLeads.of_noSyn {log : List (CallsEv Message) → List (CallsEv Message)} (none_ : NoSyn es = true := by rfl) :
    EachAt (fun done => SynLeads (log done)) es :=
  .quiet fun e member done => by
    have here := List.all_eq_true.mp none_ e member
    unfold SynLeads
    split
    · exact fun syn => by simp [syn] at here
    · trivial

end TcpLayerTopInv
