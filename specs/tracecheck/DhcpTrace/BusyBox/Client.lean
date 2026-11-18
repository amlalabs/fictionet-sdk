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

theorem captured_client_session :
    ClientSessionMust (clientMessages [discover, selecting, renewal, release]) := by
  decide +kernel

theorem discover_ok : FromClient link (.discover discover.destination.dstIp) discover := by
  decide +kernel

theorem selecting_ok :
    WithMessage discover (fun disc => WithMessage (echoId offer) fun off =>
      FromClient link
        (.requestSelecting off disc.secs discover.destination.dstIp false) selecting) := by
  decide +kernel

theorem renewal_ok :
    WithMessage (echoId ack) (fun bound =>
      FromClient link (.requestRenewing bound.yiaddr link.serverIp) renewal) := by
  decide +kernel

theorem release_ok :
    WithMessage (echoId renewed) (fun bound =>
      FromClient link (.release bound.yiaddr link.serverIp) release) := by
  decide +kernel

theorem staleRequest_ok :
    FromClient link (.requestInitReboot 0xc6336428) staleRequest := by
  decide +kernel

end DhcpTrace.BusyBox
