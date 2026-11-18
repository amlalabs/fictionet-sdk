module

public import DhcpTrace.BusyBox.Format
public import DhcpTrace.BusyBox.Client
public import DhcpTrace.BusyBox.Server.Offer
public import DhcpTrace.BusyBox.Server.Ack
public import DhcpTrace.BusyBox.Server.Nak

public section

namespace DhcpTrace.BusyBox
open Dhcp

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem captured_nak : NakConforms link 0xc6336428 staleRequest nak :=
  ⟨staleRequest_wire, nak_wire, staleRequest_ok, nak_ok⟩

theorem captured_lease_rejected : ¬ LeaseConforms link lease :=
  fun h => offer_rejected h.2.2.2.1

theorem lease_with_echo_conforms : LeaseConforms link leaseWithEcho :=
  ⟨echoedWires, captured_client_session,
    ⟨discover_ok, echoedOffer_ok, selecting_ok, echoedAck_ok, renewal_ok, echoedRenewed_ok,
      release_ok⟩⟩

end DhcpTrace.BusyBox
