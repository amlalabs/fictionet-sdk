import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedSlot
import IpLayer.Lemmas.V4.SlotFor4

/-! IP's reassembly slots before a fragment comes, through the expiry of its key and the choice of its slot. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReassemble IpLayerV6 IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {ip done : StackEffect.StackIp R MB}

/-- The slots of IP's memory are a table in which the kept first fragment of each IPv6 key
names the key's destination. No slot is held. -/
def ReasmNamed6 (ip : StackEffect.StackIp R MB) : Prop :=
  ∃ cfg protocol table, ReasmInv (ipMem R MB) cfg ip.reasm table ∧ ReasmV6Stored protocol table ∧
    ip.reasm.holding = ip.reasm.count

end StackGlue.Poll
