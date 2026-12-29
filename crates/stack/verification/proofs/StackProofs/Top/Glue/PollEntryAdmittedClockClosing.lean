import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollConfiguredBoundaryLessons
import StackProofs.Top.Glue.PollEntryAdmittedClockReach
import StackProofs.Top.Glue.PollEntryAddressedConfig
import StackProofs.Top.Glue.PollClosingSweep

/-! # Setting whether the host acquires its address keeps IP's clock -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (ipTakes ipLayer networkTakes networkTold transportsTakes transportsLearns)
open StackEffect.Tx (ipMem)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted ipUpRouted_total tcpTakes udpTakes)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section AdmittedReachAndClosing

variable {im : IpMemory}

/-- `Ip.set_acquiring4` never alters `ip.host.now`. -/
theorem ip_set_acquiring4_keeps_now {ip ip' : StackDriven.IpState im} {active : Bool}
    (h : fictionet_layer_ip.Ip.set_acquiring4 (ipMem im) ip active = ok ip') :
    ip'.host.now = ip.host.now := by
  unfold fictionet_layer_ip.Ip.set_acquiring4 at h
  split at h <;> (cases Library.ok_inj h; rfl)

end AdmittedReachAndClosing

#print axioms ip_set_acquiring4_keeps_now
end StackGlue.Poll
