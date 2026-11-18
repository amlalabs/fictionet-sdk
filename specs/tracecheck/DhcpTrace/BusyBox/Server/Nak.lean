import DhcpTrace.Decide
import DhcpTrace.BusyBox.Packets

namespace DhcpTrace.BusyBox
open Dhcp

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nak_ok :
    WithMessage staleRequest (fun req => FromServer link (.nak req) nak) := by
  decide +kernel

end DhcpTrace.BusyBox
