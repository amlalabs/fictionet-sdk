import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Calls

/-! # What the log says of a wait that a refusal ended

IP refused the segment of the row at `at_`. The row waits for the next hop it waited for, or the
log has the refused segment: `RefusalTold`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerSizeRefusal

set_option autoImplicit false

namespace TcpLayerTopTimersRowUnsentCond

/-- IP refused a segment of the connection `nm` in the calls `es`, and it is not chosen again: the log has it
as sent and lost. -/
def RefusedIn (nm : Nat) (es : List (CallsEv Msg)) : Prop :=
  (∃ pair tx more why, .unsentSeg nm pair tx more why true ∈ es) ∨
    ∃ pair t limit tx more, .pathLimited nm pair t limit tx more true ∈ es

variable {nm : Nat} {pair : Lookup.Pair AddressesRoutes.Address} {tx : Tx} {more : SendMore}

theorem RefusedIn.unsentSeg {why : IpRefusal} : RefusedIn nm [.unsentSeg nm pair tx more why true] :=
  .inl ⟨pair, tx, more, why, List.mem_singleton_self _⟩

theorem RefusedIn.lost {t limit : Nat} {current : Option CongestionVars} :
    RefusedIn nm (sizeCallsLost nm pair t limit tx more current) :=
  .inr ⟨pair, t, limit, tx, more, List.mem_cons_self ..⟩

theorem refusedIn_append {a b : List (CallsEv Msg)} :
    RefusedIn nm (a ++ b) ↔ RefusedIn nm a ∨ RefusedIn nm b := by
  simp only [RefusedIn, List.mem_append, exists_or]
  exact or_or_or_comm

/-- The log has the refused segment as sent. -/
theorem RefusedIn.sent {es : List (CallsEv Msg)} (refused : RefusedIn nm es) :
    ∃ x tx more, HostEv.conn nm x ∈ toHostLog es ∧ x.ev = .entry (.sent tx more) := by
  rcases refused with ⟨pair, tx, more, why, member⟩ | ⟨pair, t, limit, tx, more, member⟩ <;>
    obtain ⟨before, after, rfl⟩ := List.append_of_mem member <;>
    exact ⟨⟨some pair, none, .entry (.sent tx more)⟩, tx, more, by simp [toHostLog_append, toHostLog], rfl⟩

variable {M Bf Rn Rw Ow : Type}

/-- The row whose segment was refused waits as before, or the refusal is in the log. -/
def RefusalTold (mem : memory.Memory M Bf Rn Rw Ow) (at_ : Usize) (before after : Tcp M Bf Rn Rw Ow)
    (es : List (CallsEv Msg)) : Prop :=
  ∃ row, SlotSome mem before at_ row ∧
    ((∃ next, SlotSome mem after at_ next ∧ next.incarnation.wait_v6 = row.incarnation.wait_v6) ∨
      RefusedIn (slotRecordId at_ row) es)

end TcpLayerTopTimersRowUnsentCond
