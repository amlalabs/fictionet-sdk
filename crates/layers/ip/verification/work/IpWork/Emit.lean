import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_emit
import FictionetLayerIpCounted.icmp_Icmp_pop_into
import IpWork.FixedWrites
import IpWork.Loops.GroupReports
import IpWork.ReadV4
import IpWork.ReadV6Helpers
import IpWork.TickCapacityFrame
import IpWork.WriteReport

/-! # Work of copying from the queue to a caller buffer -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

/-- A fragment is written with its headers, which are read in the message `whole`, and its share of the data. -/
theorem icmp.write_fragment.work (m : icmp.Message) (whole out : Slice U8) :
    Bounded (icmp.write_fragment m whole out) (2500 + 20 * whole.length + out.length) := by
  unfold icmp.write_fragment
  bound_done

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- The first message is no longer than the octets of all the places. -/
theorem icmp.Icmp.first_bytes_length (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {N : Nat}
    (hBytes : ∀ a view, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok view → view.length ≤ N)
    (out : Slice U8) (c : Nat) (h : (icmp.Icmp.first_bytes mem self).run = ok (out, c)) : out.length ≤ N := by
  unfold icmp.Icmp.first_bytes icmp.Icmp.message_bytes at h
  run_walk h
  have := hBytes _ _ (by assumption)
  have := Counted.len_index_range (Counted.run_lift_ok h)
  omega

theorem icmp.Icmp.pop_into.work (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (out : Slice U8) {N : Nat}
    (hBytes : ∀ a view, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok view → view.length ≤ N) :
    Bounded (icmp.Icmp.pop_into mem self out) (2600 + 20 * N + out.length) := by
  have hFirst := icmp.Icmp.first_bytes_length mem self hBytes
  unfold icmp.Icmp.pop_into
  bound_done_split

theorem Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit.work
    (self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (out : Slice U8) {N : Nat}
    (hBytes : ∀ a view, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok view → view.length ≤ N) :
    Bounded (Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem self now out)
      (12000 + 20 * N + out.length + 2 * self.host.v6_len.val) := by
  have hPop := fun q => icmp.Icmp.pop_into.work mem q out hBytes
  have sizes := fun t h c => @Host.tick_capacity_sizes _ _ _ _ _ _ _ _ _ _ _ mem self.host now t h c
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit
  bound_done_split

end fictionet_layer_ip.Counted
