import NetProofs.Lemmas.Calls.HeapMemory
import NetProofs.Lemmas.Calls.IpMemory
import NetProofs.Lemmas.Calls.Layout
import NetProofs.Lemmas.Calls.LinkMemory

/-! # `owned_on`: the memory of a new network on a heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (Event HeapIp HeapLink HeapMemory Keeps NetLimits NewIpMemory NewLinkMemory messageBytesFor neighboursFor
  noticesFor Owns reassemblyFor sizesOf)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A G : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event}

/-- `cost` is the octets of all the blocks of a network on `limits`: its link's, its IP's and its sockets'. -/
def NetworkCost (A : Type) (limits : NetLimits) (cost : ℕ∞) : Prop :=
  ∃ flights neighbours notices reassembly messageBytes : Usize, flights.val = 2 * (limits.tcp.send_bytes.val / 17 + 2) ∧
    neighbours.val = neighboursFor limits ∧ notices.val = noticesFor limits ∧
    reassembly.val = reassemblyFor limits ∧ messageBytes.val = messageBytesFor limits ∧
    cost = linkCost A neighbours notices + ipCost A reassembly limits.icmp_messages messageBytes +
      memoryCost A (sizesOf limits) flights

/-- **`owned_on`**, for a layout of `limits`: new memory for the link, IP and the sockets, which owns every block granted; or
none, when one was refused and all the others went back. The heap `later` is asked nothing. -/
theorem owned_on_gives (keeps : Keeps heap log) (later : fictionet_net.iface.heap.Heap G A) (g : G) (acquire : Bool)
    {limits : NetLimits} {need : fictionet_net.net.limits.Layout} (laid : Laid limits (.Ok need)) (start : H) :
    ∃ cost, NetworkCost A limits cost ∧
      Gives heap log start cost (fictionet_net.iface.owned.owned_on acquire heap later start g (sizesOf limits) need)
        fun memory : (HeapLink × HeapIp) × HeapMemory A G =>
          (NewLinkMemory limits memory.1.1 ∧ NewIpMemory limits memory.1.2) ∧ FreshMemory (sizesOf limits) g memory.2 := by
  obtain ⟨_, _, ⟨_, tcp, _, _, _, _, udp, _, _⟩, neighbours, notices, reassembly, messages, bytes⟩ := laid
  obtain ⟨flights, count, sockets⟩ := set_memory_gives keeps later g acquire tcp udp
  refine ⟨_, ⟨flights, _, _, _, _, count, neighbours, notices, reassembly, bytes, rfl⟩, ?_⟩
  unfold fictionet_net.iface.owned.owned_on
  refine (link_memory_gives keeps neighbours notices start).next (fun _ => rfl) ?_
  intro link h newLink held
  refine .join keeps held (ip_memory_gives keeps reassembly messages bytes h) (fun _ => rfl) ?_
  intro ip h newIp held
  have both : Holding heap log start h _ (link, ip) (Owns (link, ip)) :=
    held.as fun ⟨_, _, one, two, all⟩ => all ▸ .pair one two
  exact .both (good := fun below => NewLinkMemory limits below.1 ∧ NewIpMemory limits below.2) keeps both ⟨newLink, newIp⟩ (sockets _)

end NetCalls
