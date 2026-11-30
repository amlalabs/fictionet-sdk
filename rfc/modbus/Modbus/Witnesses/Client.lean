import Modbus.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Modbus.ClientWitness
open Modbus Modbus.RoundTrip
set_option maxRecDepth 100000
#print axioms act_step

#print axioms drains
#print axioms step_confirms

#print axioms drains_example

end Modbus.ClientWitness

end
