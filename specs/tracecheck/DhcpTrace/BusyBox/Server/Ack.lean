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

theorem echoedAck_ok :
    WithMessage selecting (fun req => FromServer link (.ackRequest req) (echoId ack)) := by
  decide +kernel

theorem echoedRenewed_ok :
    WithMessage renewal (fun req => FromServer link (.ackRequest req) (echoId renewed)) := by
  decide +kernel

end DhcpTrace.BusyBox
