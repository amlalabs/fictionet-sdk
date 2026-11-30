import Modbus.Facts.ProtoSpec
import Modbus.Spec.Application

section

namespace Modbus
set_option maxRecDepth 100000
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example state).
-/
def exampleClientIdle : Client :=
  { maxTransactions := 1, maxRetries := 0, connected := true, pending := [], deviceIdStreams := [] }
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example state).
-/
def exampleClientWaiting : Client :=
  { exampleClientIdle with pending := [⟨0x1501, .readHoldingRegisters 4 1, .direct, 0, 0⟩] }
theorem exampleClientsValid :
    exampleClientIdle.WellFormed ∧ exampleClientWaiting.WellFormed := by
  have encoded : EncodesRequest (.readHoldingRegisters 4 1)
      (encodeRequest (.readHoldingRegisters 4 1)) := rfl
  simp [Client.WellFormed, ClientPendingOk, exampleClientIdle, exampleClientWaiting, encoded]

end Modbus

end
