import IpLayer.Effect.Host.Front
import IpLayer.Inv.Reports
import IpLayer.Lemmas.Multicast.ReportSource
import IpLayer.Top.Multicast.WriteIgmpPacket
import IpLayer.Top.Multicast.WriteMldPacket

/-! # `Host::write_report` writes the packet of the group call it is for -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip IpLayerTop IpLayerReports

set_option autoImplicit false

namespace IpLayerMulticast

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem igmp_written (source : U32) {kind : igmp.Kind} (notQuery : kind ≠ .Query) {group : U32}
    (reportable : igmpReportableGroup group.bv) {out : Slice U8} (room : 32 ≤ out.length) :
    ∃ n written, multicast.write_igmp_packet source kind group out = ok (some n, written) ∧
      PacketWritten (igmpPacket (igmpKindOf kind) source (igmpTo kind group) group) out written := by
  obtain ⟨⟨answer, written⟩, run, post⟩ := write_igmp_packet_spec source kind notQuery group out
  cases answer with
  | none => exact post.2.elim (absurd reportable) (fun short => by omega)
  | some n => exact ⟨n, written, run, post.2.2.2⟩

private theorem mld_written (held : List Cidr6) (kind : mld.RecordType) {group : U128}
    (reportable : mldReportableGroup group.bv) {out : Slice U8} (room : 76 ≤ out.length) :
    ∃ n written, multicast.write_mld_report_packet (linkLocalSource6 held) group kind out = ok (some n, written) ∧
      PacketWritten (mldPacket (mldRecordTypeOf kind) (linkLocalSource6 held) group) out written := by
  obtain ⟨⟨answer, written⟩, run, post⟩ := write_mld_report_packet_spec (linkLocalSource6 held) group kind out
  cases answer with
  | none => exact post.2.elim (absurd reportable) (·.elim (absurd (linkLocalSource6_valid held)) fun short => by omega)
  | some n => exact ⟨n, written, run, post.2.2.2.2⟩

/-- It is the packet from the addresses held now. -/
theorem write_report_spec {table4 : Slice Cidr4} {table6 : Slice Cidr6}
    (read4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok table4) (fits4 : h.v4_len.val ≤ table4.val.length)
    (read6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok table6) (fits6 : h.v6_len.val ≤ table6.val.length)
    {report : reports.GroupReport} (reportable : (callOf report).Reportable) {out : Slice U8}
    (room : (IpEffect.reportLen report).val ≤ out.length) :
    ∃ written, Host.write_report mem h report out = ok written ∧
      PacketWritten ((callOf report).octetsFrom (table4.val.take h.v4_len.val) (table6.val.take h.v6_len.val)) out written := by
  unfold Host.write_report
  rw [report_source4 read4 fits4, bind_ok]
  cases report with
  | Join4 group =>
    obtain ⟨n, written, run, packet⟩ := igmp_written (firstSource4 (table4.val.take h.v4_len.val)) (kind := .V2Report) (by simp)
      reportable room
    exact ⟨written, by simp [run], packet⟩
  | Leave4 group =>
    obtain ⟨n, written, run, packet⟩ := igmp_written (firstSource4 (table4.val.take h.v4_len.val)) (kind := .Leave) (by simp)
      reportable room
    exact ⟨written, by simp [run], packet⟩
  | Join6 group =>
    obtain ⟨n, written, run, packet⟩ := mld_written (table6.val.take h.v6_len.val) .ChangeToExclude reportable room
    exact ⟨written, by simp [report_source6 read6 fits6, run], packet⟩
  | Leave6 group =>
    obtain ⟨n, written, run, packet⟩ := mld_written (table6.val.take h.v6_len.val) .ChangeToInclude reportable room
    exact ⟨written, by simp [report_source6 read6 fits6, run], packet⟩

theorem reportHop_eq (report : reports.GroupReport) : IpEffect.reportHop report = (callOf report).hop := by cases report <;> rfl

theorem octetsFrom_length (report : reports.GroupReport) (held4 : List Cidr4) (held6 : List Cidr6) :
    ((callOf report).octetsFrom held4 held6).length = (IpEffect.reportLen report).val := by
  cases report <;> first | exact igmpPacket_length _ _ _ _ | exact mldPacket_length _ _ _

/-- With some reports due, the first is the one offered. -/
theorem first_due {r : reports.GroupReports} (some_ : r.len ≠ 0#usize) :
    ∃ report, reports.GroupReports.first r = ok (some report) ∧ (dueOf r).head? = some (callOf report) := by
  refine ⟨_, IpEffect.first_some some_, ?_⟩
  rw [dueOf, firstCalls, List.head?_map, List.head?_take, ite_eq_right (by scalar_tac), List.head?_eq_getElem?,
    List.getElem?_eq_getElem (by simp)]
  rfl

end IpLayerMulticast
