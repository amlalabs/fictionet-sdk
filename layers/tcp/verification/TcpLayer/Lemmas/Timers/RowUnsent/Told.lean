import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Calls

/-! # What the log says of a wait that a segment ended

The segment of the row at `at_` went, or IP refused it. The row waits for the next hop it waited for, or
the log has the segment as sent: `SegmentTold`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerSizeRefusal

set_option autoImplicit false

namespace TcpLayerTopTimersRowUnsentCond

/-- The log `es` has a segment of the connection `nm` as sent: one that went, or one that IP refused and that is
not chosen again. -/
def SentIn (nm : Nat) (es : List (CallsEv Msg)) : Prop :=
  ∃ x tx more, HostEv.conn nm x ∈ toHostLog es ∧ x.ev = .entry (.sent tx more)

variable {nm : Nat} {pair : Lookup.Pair AddressesRoutes.Address} {tx : Tx} {more : SendMore}

theorem sentIn_append {a b : List (CallsEv Msg)} : SentIn nm (a ++ b) ↔ SentIn nm a ∨ SentIn nm b := by
  simp only [SentIn, toHostLog_append, List.mem_append, or_and_right, exists_or]

theorem SentIn.unsentSeg {why : IpRefusal} : SentIn nm [.unsentSeg nm pair tx more why true] :=
  ⟨⟨some pair, none, .entry (.sent tx more)⟩, tx, more, by simp [toHostLog], rfl⟩

theorem SentIn.lost {t limit : Nat} {current : Option CongestionVars} :
    SentIn nm (sizeCallsLost nm pair t limit tx more current) :=
  sentIn_append (a := [_]).mpr (.inl ⟨⟨some pair, none, .entry (.sent tx more)⟩, tx, more, by simp [toHostLog], rfl⟩)

variable {M Bf Rn Rw Ow : Type}

/-- The row whose segment went or was refused waits as before, or the segment is in the log. -/
def SegmentTold (mem : memory.Memory M Bf Rn Rw Ow) (at_ : Usize) (before after : Tcp M Bf Rn Rw Ow)
    (es : List (CallsEv Msg)) : Prop :=
  ∃ row, SlotSome mem before at_ row ∧
    ((∃ next, SlotSome mem after at_ next ∧ next.incarnation.wait_v6 = row.incarnation.wait_v6) ∨
      SentIn (slotRecordId at_ row) es)

end TcpLayerTopTimersRowUnsentCond
