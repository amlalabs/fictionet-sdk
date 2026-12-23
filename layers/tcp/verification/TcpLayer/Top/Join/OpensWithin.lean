import RfcFormTcpSettle.Events

/-! # The row a call of the TCP host opens -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- The row an OPEN was asked for. -/
def openedRow : fictionet_interface_streams.tcp.TcpHostCall → Option Usize
  | .OpenActive row .. | .OpenPassive row .. => some row
  | _ => none

/-- A call of the host's API with settlement: an OPEN asks for one of the rows `opens`. -/
def OpensWithin (opens : Usize → Prop) : TcpSettleCall → Prop
  | .inl (call, _) => ∀ row, openedRow call = some row → opens row
  | .inr _ => True

end TcpLayerTopJoin
