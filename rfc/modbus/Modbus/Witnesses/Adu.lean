import Modbus.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Modbus.Witness
open Modbus Modbus.RoundTrip
#print axioms serverAdu_total
#print axioms serverFrame_total
#print axioms silent_adu_fails

end Modbus.Witness

end
