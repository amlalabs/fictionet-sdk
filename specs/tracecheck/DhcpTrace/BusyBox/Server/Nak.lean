module

public import DhcpTrace.Decide
import all DhcpTrace.Decide
public import DhcpTrace.BusyBox.Packets

public section

namespace DhcpTrace.BusyBox
open Dhcp

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nak_ok :
    WithMessage staleRequest (fun req => FromServer link (.nak req) nak) := by
  decide +kernel

end DhcpTrace.BusyBox
