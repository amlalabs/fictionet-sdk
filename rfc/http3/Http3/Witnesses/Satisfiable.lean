import Http3.Witnesses.Fixtures
import HttpSemantics.Witnesses.Fixtures
import Qpack.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Http3Spec.Properties.Exchange
open Http3Spec
example : controlStream = [0x00, 0x04, 0x00] := by decide +kernel

end Http3Spec.Properties.Exchange
namespace Http3Spec.Properties.DoNothing
open Http3Spec
end Http3Spec.Properties.DoNothing

end
