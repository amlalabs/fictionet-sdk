import Modbus.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Modbus.Witness
open Modbus Modbus.RoundTrip
#print axioms serve_step

set_option maxRecDepth 100000
/-- The device answers Read Holding Registers with the register's value
([APP] 6.3). -/
example : (serve demoServer [0x03, 0x00, 0x00, 0x00, 0x01]).2 =
    .normal (.readHoldingRegisters [42]) := by rfl

/-- It refuses a register it does not have with 02 ([APP] 6.3, figure 14). -/
example : (serve demoServer [0x03, 0x00, 0x08, 0x00, 0x01]).2 = .exception .illegalDataAddress := by
  rfl

#print axioms silent_server_fails

end Modbus.Witness

end
