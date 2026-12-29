import NetProofs.Lemmas.Calls.HeapMemory
import NetProofs.Lemmas.Calls.Layout
import NetProofs.Lemmas.Calls.LinkMemory

/-! # `owned_on`: the memory of a new network on a heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (Event HeapLink HeapMemory Keeps NetLimits NewLinkMemory Owns neighboursFor noticesFor sizesOf)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A G : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event}

/-- `cost` is the octets of all the blocks of a network on `limits`: its link's and its sockets'. -/
def NetworkCost (A : Type) (limits : NetLimits) (cost : ℕ∞) : Prop :=
  ∃ flights neighbours notices : Usize, flights.val = 2 * (limits.tcp.send_bytes.val / 17 + 2) ∧
    neighbours.val = neighboursFor limits ∧ notices.val = noticesFor limits ∧
    cost = linkCost A neighbours notices + memoryCost A (sizesOf limits) flights

/-- **`owned_on`**, for a layout of `limits`: new memory for the link and the sockets, which owns every block granted; or
none, when one was refused and all the others went back. The heap `later` is asked nothing. -/
theorem owned_on_gives (keeps : Keeps heap log) (later : fictionet_net.iface.heap.Heap G A) (g : G) (acquire : Bool)
    {limits : NetLimits}
    {need : fictionet_net.net.limits.Layout} (laid : Laid limits (.Ok need)) (start : H) :
    ∃ cost, NetworkCost A limits cost ∧
      Gives heap log start cost (fictionet_net.iface.owned.owned_on acquire heap later start g (sizesOf limits) need)
        fun memory : HeapLink × HeapMemory A G => NewLinkMemory limits memory.1 ∧ FreshMemory (sizesOf limits) g memory.2 := by
  obtain ⟨_, _, ⟨_, tcp, _, _, _, _, udp, _, _⟩, neighbours, notices⟩ := laid
  obtain ⟨flights, count, sockets⟩ := set_memory_gives keeps later g acquire tcp udp
  refine ⟨_, ⟨flights, _, _, count, neighbours, notices, rfl⟩, ?_⟩
  unfold fictionet_net.iface.owned.owned_on
  refine (link_memory_gives keeps neighbours notices start).next (fun _ => rfl) ?_
  exact fun newLink held => .both keeps held newLink (sockets _)

end NetCalls
