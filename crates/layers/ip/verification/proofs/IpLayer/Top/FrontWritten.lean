import IpLayer.Lemmas.EmitReport
import IpLayer.Top.FrameGone
import IpLayer.Top.Offered

/-! # The packet that `prepare` offered is the one `emit` writes

It is the first report of a group that is due, or else the first message of the ring. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerQueue IpLayerWire
open IpLayerMulticast IpLayerReports

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The message that IP writes next is a frame of which `P` holds: `emit` writes its octets, to the next hop offered. -/
def NextOwed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (P : StackBoundary.Frame → Prop) : Prop :=
  ∀ ⦃head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)⦄ ⦃now : U64⦄ ⦃out out' : Slice U8⦄ ⦃ip'⦄,
    Offered mem ip.host head → out.length = head.len.val →
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out = ok (ip', out') →
    ∃ f, P f ∧ addrOf head.requested.next_hop = f.nextHop ∧ wire out'.val = f.bytes ∧ head.requested.tos.val = f.tos

/-- What holds of the first message owed, and of every report due, holds of the next that is written. -/
theorem _root_.IpLayerQueue.Owes.next (laws : MemLaws mem) {owed : List StackBoundary.Frame}
    (owes : Owes mem ip.host.icmp owed) {table4 : Slice Cidr4} {table6 : Slice Cidr6}
    (read4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip.host.v4 = ok table4)
    (fits4 : ip.host.v4_len.val ≤ table4.val.length)
    (read6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip.host.v6 = ok table6)
    (fits6 : ip.host.v6_len.val ≤ table6.val.length)
    {P : StackBoundary.Frame → Prop} (first : ∀ f ∈ owed.head?, P f)
    (due : ∀ call ∈ dueOf ip.host.reports, call.Reportable ∧
      P (call.frameFrom (table4.val.take ip.host.v4_len.val) (table6.val.take ip.host.v6_len.val))) : NextOwed mem ip P := by
  intro head now out out' ip' offered size ran
  by_cases none_ : ip.host.reports.len = 0#usize
  · obtain ⟨f, _, rfl, asked⟩ := offered.message laws none_ owes
    exact ⟨f, first f rfl, asked.hop, (emit_owes laws none_ owes ran).1 f rfl (size.trans asked.len), asked.tos⟩
  · obtain ⟨report, due_, head_⟩ := first_due none_
    cases Library.ok_inj ((IpEffect.host_front_report due_).symm.trans (offered.front laws))
    obtain ⟨-, drop, -⟩ | ⟨none, _⟩ := IpEffect.emit_gone ran
    · obtain ⟨reportable, holds⟩ := due _ (List.mem_of_mem_head? head_)
      obtain ⟨_, _, -, run, wrote⟩ := emit_report due_ drop reportable read4 fits4 read6 fits6 now size
      exact ⟨_, holds, congrArg addrOf (reportHop_eq report), (Library.ok_pair_inj (ran.symm.trans run)).2 ▸ wrote, rfl⟩
    · exact absurd none none_

end IpLayerTop
