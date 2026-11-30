import Modbus.Witnesses.Fixtures

section

namespace Modbus.RoundTrip
open Modbus
open scoped Modbus
set_option maxRecDepth 100000
#print axioms encodes_reply
#print axioms encodes_exception
#print axioms other_252

end Modbus.RoundTrip

end
