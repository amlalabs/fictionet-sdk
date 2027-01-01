import IpLayer.Effect.Ip.Emit
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Multicast.WriteReport

/-! # `Ip::emit` writes the first report of a group that is due -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerWire
open IpLayerMulticast IpLayerReports

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- With a report due, `emit` writes the packet of the first, made for the addresses held now. -/
theorem emit_report {report : reports.GroupReport} {left : reports.GroupReports}
    (first : reports.GroupReports.first ip.host.reports = ok (some report))
    (drop : reports.GroupReports.drop_first ip.host.reports = ok left) (reportable : (callOf report).Reportable)
    {table4 : Slice Cidr4} {table6 : Slice Cidr6}
    (read4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip.host.v4 = ok table4)
    (fits4 : ip.host.v4_len.val ≤ table4.val.length)
    (read6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip.host.v6 = ok table6)
    (fits6 : ip.host.v6_len.val ≤ table6.val.length) (now : U64) {out : Slice U8}
    (size : out.length = (IpEffect.reportLen report).val) :
    ∃ clock out', clock.val = max ip.host.now.val (min now.val (U64.max - 1)) ∧
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out =
        ok ({ ip with host := { ip.host with now := clock, reports := left } }, out') ∧
      wire out'.val = (callOf report).octetsFrom (table4.val.take ip.host.v4_len.val) (table6.val.take ip.host.v6_len.val) := by
  obtain ⟨clock, _, tick⟩ := host_tick_val mem ip.host now
  obtain ⟨out', wrote, packet⟩ :=
    write_report_spec (h := { ip.host with now := clock }) read4 fits4 read6 fits6 reportable size.ge
  refine ⟨clock, out', tick.eff_val, ?_, ?_⟩
  · unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit
    rw [tick.run, tick.host_eq]
    simp only [Std.uncurry_apply_pair, bind_ok, first, wrote, drop]
  · have whole := packet.front
    rwa [octetsFrom_length, List.take_of_length_le (packet.length_eq.trans size).le] at whole

end IpLayerTop
