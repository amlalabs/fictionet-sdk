import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.Host_mld_report_source_loop
import FictionetLayerIpCounted.Host_write_report
import IpWork.FixedMessageWork
import IpWork.FixedWrites

/-! # Work of writing the report of a group call

The report has a fixed length. The walk for the link-local address it leaves from is the only part that grows. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem igmp.put16.work (out : Slice U8) (j : Usize) (value : U16) :
    Bounded (igmp.put16 out j value) 4 := by
  unfold igmp.put16
  have octets := @fictionet_proto_ip.Counted.lifted_array_slice_length U8
  bound_done

theorem igmp.put32.work (out : Slice U8) (j : Usize) (value : U32) :
    Bounded (igmp.put32 out j value) 6 := by
  unfold igmp.put32
  have octets := @fictionet_proto_ip.Counted.lifted_array_slice_length U8
  bound_done

theorem igmp.write.work (out : Slice U8) (message : igmp.Message) :
    Bounded (igmp.write out message) 150 := by
  unfold igmp.write igmp.HEADER_LEN
  bound_done

theorem multicast.write_igmp_header.work (src dst : U32) (header : Slice U8) :
    Bounded (multicast.write_igmp_header src dst header) 200 := by
  unfold multicast.write_igmp_header multicast.IGMP_IPV4_HEADER
  have octets := @fictionet_proto_ip.Counted.lifted_array_slice_length U8
  bound_done

theorem multicast.write_igmp_packet.work (src : U32) (kind : igmp.Kind) (group : U32) (out : Slice U8) :
    Bounded (multicast.write_igmp_packet src kind group out) 400 := by
  unfold multicast.write_igmp_packet
  bound_done

theorem mld.put16.work (out : Slice U8) (j : Usize) (value : U16) :
    Bounded (mld.put16 out j value) 4 := by
  unfold mld.put16
  have octets := @fictionet_proto_ip.Counted.lifted_array_slice_length U8
  bound_done

theorem mld.put128.work (out : Slice U8) (j : Usize) (value : U128) :
    Bounded (mld.put128 out j value) 18 := by
  unfold mld.put128
  have octets := @fictionet_proto_ip.Counted.lifted_array_slice_length U8
  bound_done

theorem mld.write_v2_report_single.work (src dst : U128) (record : mld.ReportRecord) (out : Slice U8) :
    Bounded (mld.write_v2_report_single src dst record out) 11500 := by
  unfold mld.write_v2_report_single mld.SINGLE_REPORT_LEN
  bound_done

theorem multicast.write_mld_report_packet.work (src group : U128) (kind : mld.RecordType) (out : Slice U8) :
    Bounded (multicast.write_mld_report_packet src group kind out) 11600 := by
  unfold multicast.write_mld_report_packet
  have octets := @fictionet_proto_ip.Counted.lifted_array_slice_length U8
  bound_done

theorem Host.mld_report_source_loop_rounds_le (len : Usize) (addresses : Slice Cidr6) (j : Usize) :
    Bounded (Host.mld_report_source_loop len addresses j) (2 * (len.val - j.val)) := by
  generalize left : len.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst left
    rw [Host.mld_report_source_loop]
    bound_ite
    · obtain ⟨next, step, after⟩ := Loop.loopIndex_next j len (by scalar_tac)
      have rest := ih _ (by scalar_tac) next rfl
      clear ih
      bound_done
    · bound_done

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

theorem Host.mld_report_source.work (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Bounded (Host.mld_report_source mem host) (2 + 2 * host.v6_len.val) := by
  have walk := fun addresses => Host.mld_report_source_loop_rounds_le host.v6_len addresses 0#usize
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at walk
  unfold Host.mld_report_source
  bound_done

theorem Host.write_report.work (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (report : reports.GroupReport)
    (out : Slice U8) : Bounded (Host.write_report mem host report out) (11700 + 2 * host.v6_len.val) := by
  unfold Host.write_report
  bound_done_split

end fictionet_layer_ip.Counted
