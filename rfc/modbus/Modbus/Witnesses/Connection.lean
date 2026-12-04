import Modbus.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Modbus.Witness
open Modbus Modbus.RoundTrip Modbus.ClientWitness
#print axioms accept_total
#print axioms open_total
#print axioms modbus_satisfiable

end Modbus.Witness

end
