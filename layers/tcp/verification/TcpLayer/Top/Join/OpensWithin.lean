import RfcFormTcpSettle.Events

/-! # The row a call of the TCP host numbers

An OPEN names its row with the next generation, and a settlement clears the generation of its row. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- The row an OPEN was asked for. -/
def openedRow : fictionet_interface_streams.tcp.TcpHostCall → Option Usize
  | .OpenActive row .. | .OpenPassive row .. => some row
  | _ => none

/-- A call of the host's API with settlement: an OPEN or a settlement asks for one of the rows `opens`. -/
def OpensWithin (opens : Usize → Prop) : TcpSettleCall → Prop
  | .inl (call, _) => ∀ row, openedRow call = some row → opens row
  | .inr (.inl at_) => opens at_
  | .inr (.inr ()) => True

/-- A call with its answer: only an OPEN that was answered with a name, and a settlement, number a row,
and it is one of the rows `opens`. -/
def NumbersWithin (opens : Usize → Prop) : TcpSettleCall → TcpSettleAnswer → Prop
  | .inl (call, _), .inl (.Named _, _) => ∀ row, openedRow call = some row → opens row
  | .inr (.inl at_), _ => opens at_
  | _, _ => True

theorem OpensWithin.numbers {opens : Usize → Prop} {question : TcpSettleCall} (within : OpensWithin opens question)
    (answer : TcpSettleAnswer) : NumbersWithin opens question answer := by
  unfold NumbersWithin
  split <;> first | exact within | trivial

end TcpLayerTopJoin
