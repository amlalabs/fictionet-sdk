import Modbus.Witnesses.Fixtures

section

namespace Modbus.RoundTrip
open Modbus
open scoped Modbus
set_option maxRecDepth 100000
#print axioms decodeRequest_encode
#print axioms decodeRequest_valid
#print axioms encodeRequest_padding

end Modbus.RoundTrip

end
