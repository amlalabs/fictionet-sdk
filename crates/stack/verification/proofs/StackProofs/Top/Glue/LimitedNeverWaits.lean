import LinkLayer.Top.SendTo
import StackProofs.Top.Glue.PathWaits4

/-! # A datagram to 255.255.255.255 waits for no layer below

IP sends it to that address itself, from any source, and Link asks nobody for the link address of all stations. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerTop
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {i : p.Iface} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}

/-- What IP takes, and what then waits for IP or for Link, does not go to 255.255.255.255. -/
theorem waits_not_limited (at_ : LowerAt m (unlimitedStack i.stack)) {answer ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (answer, ip)) (takes : ∀ why, answer ≠ .Never why)
    (waits : ∀ ready, answer = .Now ready →
      ∃ headed, p.link.takes.LayerInst.header i.stack.link ready.requested = ok (.Later, headed)) :
    request.destination ≠ .V4 (core.num.U32.to_be_bytes core.num.U32.MAX) := by
  intro to_
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj (carries.header.symm.trans ran)
  obtain ⟨_, _, _, _, _, _, unified⟩ := at_.ip
  obtain ⟨_, reads⟩ := IpReads.exists StackDriven.ipMem_laws i.stack.ip
  obtain ⟨ready, is, goes⟩ := unified.inv.routed.header_limited4 reads to_ carries.decides takes
  obtain ⟨_, later⟩ := waits ready is
  exact header_limited_not_later goes later

#print axioms waits_not_limited

end StackGlue.Poll
