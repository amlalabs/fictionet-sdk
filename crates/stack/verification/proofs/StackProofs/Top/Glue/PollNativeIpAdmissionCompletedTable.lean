import IpLayer.Lemmas.V4.SlotFor4
import StackProofs.Top.Glue.PollNativeIpAdmissionKept

/-! What IP's reassembly slots hold of an IPv6 datagram. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerReassemble IpLayerV6 IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The slots of IP's memory are a table in which the kept first fragment of each IPv6 key
names the key's destination. No slot is held. -/
def ReasmNamed6 (ip : StackEffect.StackIp im) : Prop :=
  ∃ cfg protocol table, ReasmInv (ipMem im) cfg ip.reasm table ∧ ReasmV6Stored protocol table ∧
    ip.reasm.holding = ip.reasm.count

end StackGlue.Poll
