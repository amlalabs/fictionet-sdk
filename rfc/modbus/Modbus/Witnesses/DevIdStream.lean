import Modbus.Facts.DevIdStream
import Modbus.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Modbus.Witness
open Modbus
set_option maxRecDepth 100000
#print axioms devId_stream_ends
#print axioms twoPageStream

end Modbus.Witness

end
