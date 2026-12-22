import IpLayer.Top.Rfc.NoticeReconfig
import IpLayer.Effect.AddressReport
import IpLayer.Effect.Ip.Unblocked

/-! # A report of the link that changes no IPv6 address

A report (`ToIp::Address`, RFC 4862 5.4, 5.4.5, 5.5.4) that leaves the addresses `rfc/ip` has as they
were leaves IP's own table as it was: IP does not set its addresses again. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- IP takes the report `r_` of the link. If the configured addresses of `v`, those IP's table reads
as, are the same after the report as before it, IP's table is the one it had. -/
theorem arrive_address_unchanged (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {r_ : fictionet_interface_packets.AddressReport} {v : Whole.Six}
    (small : s.host.six.len.val ≤ 8)
    (reads : v.configured = IpLayerSend.configuredOf s.host.six)
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem).arrive
      s now (.Address r_) = ok (.Done, s'))
    (same : (v.report (RfcFormIpReading.ipAddressReportOf r_)).configured = v.configured) :
    s'.host.six = s.host.six := by
  obtain ⟨six1, ch, -, -, -, -, -, call, -, still, moved⟩ :=
    IpLayerSix.address6_report mem s (callNow now) r_ small reads
  have quiet : ch = false := by
    cases ch
    · rfl
    · exact absurd same (moved rfl)
  have whole : Ip.address6 mem s (callNow now) r_ = ok s := by rw [call, still quiet, quiet]; rfl
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address r_) = _ at run
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at run
  rw [call_time_eq, bind_ok] at run
  change (do
    let s1 ← Ip.address6 mem s (callNow now) r_
    let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
    ok (fictionet_core.layer.Arrival.Done, s2)) = _ at run
  rw [whole, bind_tc_ok] at run
  rcases IpEffect.ip_lower_progress_effect mem s with kept | cleared
  · rw [kept, bind_tc_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
  · rw [cleared, bind_tc_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]

end IpLayerTop
