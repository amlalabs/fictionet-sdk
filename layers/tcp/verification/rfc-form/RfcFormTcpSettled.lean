import RfcFormTcpCalls

/-! # Names an application let go outside its calls

`HostReceiveRefusedOk` (RFC 9293 section 3.10.3: "connection does not exist") lets a host
refuse a RECEIVE on a name that is settled. `settled i nm` says that `nm` is settled from the
first `i` events of the log on. The call form has no event for `Tcp::unseat`, which takes a
CLOSED row and its name out of a place, so a statement says here which names it settles. -/

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

/-- Names once settled stay settled. -/
def Lasting (settled : Nat → Nat → Prop) : Prop := ∀ i j nm, i ≤ j → settled i nm → settled j nm

/-- What was settled before, and from the end of the log `l` on the names `l` has of the
place `at_`. -/
def SettledFrom {Message : Type} (settled : Nat → Nat → Prop) (l : List (CallsEv Message))
    (at_ : Aeneas.Std.Usize) : Nat → Nat → Prop :=
  fun i nm => settled i nm ∨ (l.length ≤ i ∧ nameRow nm = at_.val ∧ nm ∈ HostForm.names (toHostLog l))

theorem Lasting.settledFrom {Message : Type} {settled : Nat → Nat → Prop} (lasting : Lasting settled)
    (l : List (CallsEv Message)) (at_ : Aeneas.Std.Usize) : Lasting (SettledFrom settled l at_) :=
  fun i j nm le => .imp (lasting i j nm le) fun ⟨from_, rest⟩ => ⟨from_.trans le, rest⟩

end TcpProtoSpec.HostCalls
