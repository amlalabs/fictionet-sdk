import NetProofs.Lemmas.Calls.HeapMemory
import NetProofs.Lemmas.Calls.IpMemory
import NetProofs.Lemmas.Calls.Layout
import NetProofs.Lemmas.Calls.LinkMemory

/-! # `owned_on`: the memory of a new network on a heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (Event Grows HeapIp HeapLink HeapMemory Keeps NetLimits NewIpMemory NewLinkMemory NewMemory Owns sizesOf startBytesFor StartPlaces StartQueues)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A G : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event}

/-- `cost` is the octets of all the blocks of a network on `limits`: its link's, its IP's and its sockets'. -/
def NetworkCost {A G : Type} (later : fictionet_net.iface.heap.Heap G A) (limits : NetLimits) (cost : ℕ∞) : Prop :=
  ∃ need octets placed queued, Lengths limits need ∧ startBytesFor later limits octets.val ∧ (∀ asked, StartPlaces later asked (placed asked)) ∧
    (∀ asked, StartQueues later asked (queued asked)) ∧
    cost = linkCost A need.neighbors need.link_notices + ipCost A need.reassembly need.messages octets +
      memoryCost A limits need.sockets.tcp need.sockets.udp placed queued

/-- **`owned_on`**, for a layout of `limits`: new memory for the link, IP and the sockets, which owns every block granted; or
none, when one was refused and all the others went back. The heap `later` is asked nothing. -/
theorem owned_on_gives (keeps : Keeps heap log) {later : fictionet_net.iface.heap.Heap G A} (grows : Grows later) (g : G × G × G)
    (acquire : Bool) {limits : NetLimits} {need : fictionet_net.net.limits.Layout} (laid : Laid limits (.Ok need)) (start : H) :
    ∃ cost, NetworkCost later limits cost ∧
      Gives heap log start cost (fictionet_net.iface.owned.owned_on acquire heap later start g (sizesOf limits) need)
        fun memory : (HeapLink × HeapIp A G) × HeapMemory A G =>
          (NewLinkMemory limits memory.1.1 ∧ NewIpMemory later limits g.1 memory.1.2) ∧ NewMemory later limits g.2 memory.2 := by
  have ⟨_, _, lengths⟩ := laid
  have ⟨tcp, udp, neighbours, notices, reassembly, messages, bytes, first⟩ := lengths
  obtain ⟨octets, starts, ip⟩ := ip_memory_gives keeps grows g.1 reassembly messages bytes first
  obtain ⟨placed, queued, places, queues, sockets⟩ := set_memory_gives keeps grows g.2 acquire tcp udp
  refine ⟨_, ⟨need, octets, placed, queued, lengths, starts, places, queues, rfl⟩, ?_⟩
  unfold fictionet_net.iface.owned.owned_on
  refine (link_memory_gives keeps neighbours notices start).next (fun _ => rfl) ?_
  intro link h newLink held
  refine .join keeps held (ip h) (fun _ => rfl) ?_
  intro ip h newIp held
  have both : Holding heap log start h _ (link, ip) (Owns (link, ip)) :=
    held.as fun ⟨_, _, one, two, all⟩ => all ▸ .pair one two
  exact .both (good := fun below => NewLinkMemory limits below.1 ∧ NewIpMemory later limits g.1 below.2) keeps both ⟨newLink, newIp⟩ (sockets _)

end NetCalls
