import Modbus.Facts.DevIdStream
import Modbus.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Modbus.Witness
open Modbus
#print axioms devId_stream_ends
#print axioms twoPageStream

end Modbus.Witness

end
