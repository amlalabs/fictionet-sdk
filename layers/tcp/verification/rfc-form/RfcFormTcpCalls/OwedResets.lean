import RfcFormTcpCalls.Bridge

/-! # What a connection owes for a segment is a reset, and the segment has the time of its call

`connRstOwe` logs a segment and the reset it is owed as one event at `t`. The segment has a time of its
own, and the form asks for no relation of the two, nor does it say that what is owed is a reset. This TCP dates
the segment at the call and owes a reset: every step keeps `OwedResets`. -/

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Message : Type} {l es : List (CallsEv Message)}

/-- What is queued for a segment is a reset, and the segment is dated at the call that took it. -/
def OwedResets (l : List (CallsEv Message)) : Prop :=
  ∀ t nm pair x m tx more, .connRstOwe t nm pair x m tx more ∈ l →
    x.t = t ∧ tx.seg.header.flags.rst = true

/-- No event of `es` queues a reset for a segment. -/
def NoConnRst (es : List (CallsEv Message)) : Bool :=
  es.all fun | .connRstOwe .. => false | _ => true

end TcpProtoSpec.HostCalls
