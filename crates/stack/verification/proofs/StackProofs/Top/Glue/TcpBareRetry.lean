import IpLayer.Top.HeaderForm
import IpLayer.Top.HeaderReady
import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.SendTo
import StackProofs.Top.Glue.LookupRetry
import StackProofs.Top.Glue.TcpPrepare
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth

/-! # The bare IP Link decision

A bare link needs no address resolution. The fused TCP prepare checks
the destination family and uses IP's size decision. The joined prepare
also checks the next hop and the Link MTU. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

open StackDriven.Prepare (networkTakes ipLayer ipTakes ipLearns linkTold)

variable {im : IpMemory} {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- IP's ready packet is bounded by the outgoing family's cached payload limit
plus the IP header. Path-specific reductions can only lower that bound. -/
theorem ip_ready_bytes_le (s : stackOn! lm im) (request : IpSend U32 Unit) (header : layer.Header (Frame U32))
    (ready : (ipLayer im).header s.ip request = ok (.Now header, s.ip)) :
    header.requested.bytes.val ≤ match request.destination with
      | .V4 _ => 20 + s.ip.host.payload_max.1.val
      | .V6 _ => 40 + s.ip.host.payload_max.2.val := by
  have form := IpLayerTop.header_form (IpLayerTop.header_ready.mp ready).1
  cases family : request.destination <;> rw [IpLayerTop.FormOf, family] at form <;> exact form.2.2.2

/-- With the IP payload limit and Link MTU aligned, a supported bare
next hop adds a zero-length header to an IP-ready packet. -/
theorem bare_ip_ready_header (s : stackOn! lm im) (pending : layer.Pending (Frame U32))
    (request : IpSend U32 Unit) (header : layer.Header (Frame U32))
    (medium : s.link.medium = .Ip)
    (ipReady : (ipLayer im).header s.ip request = ok (.Now header, s.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (aligned : (match request.destination with
      | .V4 _ => 20 + s.ip.host.payload_max.1.val
      | .V6 _ => 40 + s.ip.host.payload_max.2.val) ≤ (LinkEffect.sendMtu s.link header.requested.next_hop).val) :
    (networkTakes lm im).LayerInst.header ⟨s.link, s.ip, pending⟩ request =
      ok (.Now ⟨header.len, (), header.least⟩, ⟨s.link, s.ip, pending⟩) :=
  bare_network_header s pending request header medium ipReady enabled
    (not_lt.mpr (Nat.le_trans (ip_ready_bytes_le s request header ipReady) aligned))

#print axioms bare_ip_ready_header
end StackGlue
