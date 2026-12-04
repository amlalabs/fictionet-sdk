import RestsOnFoundations
import ModbusAdu

/-! The release theorems of the library `protoModbus`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  ModbusAdu.encode_adu_refines
