import RfcFormTcpSettle.Events

/-! # The row whose holder a call of the TCP host changes

An OPEN names its row with the next generation, a RELEASE leaves its row released, and a settlement clears
its row of both. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- The row an OPEN or a RELEASE was asked for. -/
def holderRow : fictionet_interface_streams.tcp.TcpHostCall → Option Usize
  | .OpenActive row .. | .OpenPassive row .. => some row
  | .Release who => some who.row
  | _ => none

/-- A call of the host's API with settlement: an OPEN, a RELEASE or a settlement asks for one of the rows `opens`. -/
def OpensWithin (opens : Usize → Prop) : TcpSettleCall → Prop
  | .inl (call, _) => ∀ row, holderRow call = some row → opens row
  | .inr (.inl (at_, _)) => opens at_
  | .inr (.inr ()) => True

/-- A call with its answer: only an OPEN that was answered with a name, a RELEASE that was taken and
a settlement that was done change who holds a row, and it is one of the rows `opens`. -/
def NumbersWithin (opens : Usize → Prop) : TcpSettleCall → TcpSettleAnswer → Prop
  | .inl (call, _), .inl (.Named _, _) | .inl (call, _), .inl (.Taken, _) =>
    ∀ row, holderRow call = some row → opens row
  | .inr (.inl (at_, _)), .inr (.inl true) => opens at_
  | _, _ => True

theorem OpensWithin.numbers {opens : Usize → Prop} {question : TcpSettleCall} (within : OpensWithin opens question)
    (answer : TcpSettleAnswer) : NumbersWithin opens question answer := by
  unfold NumbersWithin
  split <;> first | exact within | trivial

theorem NumbersWithin.mono {opens more : Usize → Prop} (sub : ∀ i, opens i → more i) {question : TcpSettleCall}
    {answer : TcpSettleAnswer} (within : NumbersWithin opens question answer) : NumbersWithin more question answer := by
  unfold NumbersWithin at within ⊢
  split <;> first | exact fun row is => sub _ (within row is) | exact sub _ within | trivial

end TcpLayerTopJoin
