import DnsOptPacket
import DnsAnswerWellformed

namespace DnsEngine.Interface

open Dns (RR)

/-- A record that `Zone.Valid` accepts has a checked RDATA layout and an
actual sender encoding: the engine's zone-content check implies the codec's
provisioning check (`Provisioned`, RFC 1035 sections 3.3, 3.4, 4.1.3;
RFC 2181 section 8). -/
theorem zone_record_wireValid {z : Zone} (hz : z.Valid) {r : RR} (hr : r ∈ z.records) :
    r.WireValid := by
  obtain ⟨_, _, hcls, _, _, hrecords, _⟩ := hz
  obtain ⟨hname, _, hrc, httl, hopt, hqo, _, hload⟩ := hrecords r hr
  refine rr_wireValid ⟨hname, hload, hopt⟩ (by omega) ?_
    (AnswerWellformed.srv_shape hload) ?_
  · simp only [Dns.RRType.isQueryOnly, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  · intro hany
    rw [hrc] at hany
    exact absurd hany hcls

/-- Every zone list the engine accepts is provisionable. -/
theorem zonesValid_provisioned {zs : List Zone} (hz : ZonesValid zs) : Provisioned zs :=
  fun z hm _ hr => zone_record_wireValid (hz.1 z hm) hr

#print axioms zone_record_wireValid
#print axioms zonesValid_provisioned

end DnsEngine.Interface
