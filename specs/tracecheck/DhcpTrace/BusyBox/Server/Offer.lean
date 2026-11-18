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

theorem offer_rejected :
    ¬ (WithMessage discover fun req => FromServer link (.offer req) offer) := by
  decide +kernel

theorem echoedOffer_ok :
    WithMessage discover (fun req => FromServer link (.offer req) (echoId offer)) := by
  decide +kernel

end DhcpTrace.BusyBox
