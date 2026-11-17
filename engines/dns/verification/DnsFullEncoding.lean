import DnsOptPacket
import DnsCountEncoding
import DnsPacketization

namespace DnsEngine.Interface

theorem optMessage_fullEncoding (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (opt : Option Dns.Opt) (hqs : ∀q ∈ qs, q.qname.Valid)
    (hrs : ∀r ∈ an ++ ns ++ ar, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (ho : ∀o, opt = some o → o.options = [])
    (hs : Dns.SenderRules ⟨h, qs, an, ns, ar.map .rr ++ opt.toList.map .opt⟩) :
    ∃ bytes, Dns.FullEncoding ⟨h, qs, an, ns, ar.map .rr ++ opt.toList.map .opt⟩ bytes := by
  let m : Dns.Message := ⟨h, qs, an, ns, ar.map .rr ++ opt.toList.map .opt⟩
  have hrecords : m.records = an ++ ns ++ ar := by
    simp only [m, Dns.Message.records, rr_option_additionalRRs]
  by_cases hfit : Dns.CountsFit m
  · have hbounds : qs.length < 2^16 ∧ an.length < 2^16 ∧
        ns.length < 2^16 ∧ ar.length + opt.toList.length < 2^16 := by
      simp only [Dns.CountsFit, m, List.length_append, List.length_map] at hfit
      omega
    obtain ⟨hq,ha,hn,hr⟩ := hbounds
    exact ⟨some (flatOptMessage h qs an ns ar opt),
      optMessage_encodes h qs an ns ar opt hqs hrs ho hq ha hn hr hs⟩
  · refine ⟨none, hfit, ?_, hqs⟩
    intro r hr
    have hr' : r ∈ an ++ ns ++ ar := hrecords ▸ hr
    exact sender_record_wireValid hs hr (hrs r hr')

#print axioms optMessage_fullEncoding

end DnsEngine.Interface
