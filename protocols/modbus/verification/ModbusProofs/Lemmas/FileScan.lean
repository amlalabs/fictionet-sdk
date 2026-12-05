import ModbusProofs.Effect.FileScan

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus

namespace ModbusFileScan

abbrev AccountResult := ModbusEffect.AccountResult

/-- Accounting one complete file sub-request returns for every native
state. The budget is reduced exactly when that sub-response fits; once
overflow has been seen it remains recorded. -/
theorem account_spec (s : modbus.FileReadScan) (sub : modbus.FileReadSub) :
    ∃ t, AccountResult s sub t :=
  ModbusEffect.account_effect s sub

#print axioms account_spec

end ModbusFileScan
