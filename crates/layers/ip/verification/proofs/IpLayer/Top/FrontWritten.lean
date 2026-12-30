import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Queue.Front
import IpLayer.Lemmas.Queue.Pop
import IpLayer.Lemmas.Queue.SlotPush

/-! # The first message owed is the one `emit` writes

`front` offers the first message of the ring, with its next hop, and `emit` writes its octets. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerQueue IpLayerWire

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The message that IP writes next is a frame of which `P` holds: `emit` writes its octets, to the next hop offered. -/
def NextOwed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (P : StackBoundary.Frame → Prop) : Prop :=
  ∀ ⦃head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)⦄ ⦃now : U64⦄ ⦃out out' : Slice U8⦄ ⦃ip'⦄,
    icmp.Icmp.front mem ip.host.icmp = ok (some head) → out.length = head.len.val →
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem ip now out = ok (ip', out') →
    ∃ f, P f ∧ addrOf head.requested.next_hop = f.nextHop ∧ wire out'.val = f.bytes ∧ head.requested.tos.val = f.tos

/-- What holds of the first message owed holds of the next that is written. -/
theorem _root_.IpLayerQueue.Owes.next (laws : MemLaws mem) {owed : List StackBoundary.Frame}
    (owes : Owes mem ip.host.icmp owed)
    {P : StackBoundary.Frame → Prop} (first : ∀ f ∈ owed.head?, P f) : NextOwed mem ip P := by
  intro head now out out' ip' front size ran
  obtain ⟨_, read, none_, some_⟩ := front_spec mem _ owed owes
  cases Library.ok_inj (read.symm.trans front)
  cases owed with
  | nil => cases none_ rfl
  | cons f rest =>
    obtain ⟨_, same, length, hop, -, tos, -⟩ := some_ f rest rfl
    cases same
    obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    iterate 2 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, pop, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    cases Library.ok_inj ((host_tick_spec mem ip.host now).symm.trans tick)
    obtain ⟨_, _, post⟩ := pop_into_spec mem laws _ f rest out owes (size.trans length)
    cases Library.ok_inj (pop.symm.trans post.run)
    exact ⟨f, first f rfl, hop, post.out_wire, tos⟩

end IpLayerTop
