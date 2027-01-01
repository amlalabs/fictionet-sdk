import IpLayer.Top.HeaderForm
import IpLayer.Top.HeaderReady
import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.TcpPrepare

/-! # The length of a packet IP is ready to send -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue

variable {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory}

/-- IP's ready packet is bounded by the outgoing family's cached payload limit
plus the IP header. Path-specific reductions can only lower that bound. -/
theorem ip_ready_bytes_le (s : stackOn! lm im) (request : IpSend U32 fictionet_interface_datagrams.Leading) (header : layer.Header (Frame U32))
    (ready : (ipLayer im).header s.ip request = ok (.Now header, s.ip)) :
    header.requested.bytes.val ≤ match request.destination with
      | .V4 _ => 20 + s.ip.host.payload_max.1.val
      | .V6 _ => 40 + s.ip.host.payload_max.2.val := by
  have form := IpLayerTop.header_form (IpLayerTop.header_ready.mp ready).1
  cases family : request.destination <;> rw [IpLayerTop.FormOf, family] at form <;> exact form.2.2.2

end StackGlue
