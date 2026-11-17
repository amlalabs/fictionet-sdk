import DnsOptPacket
import DnsCountEncoding

namespace DnsEngine.Interface

theorem optMessage_fullEncoding (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (opt : Option Dns.Opt) (hqs : ∀q ∈ qs, q.qname.Valid)
    (hrs : ∀r ∈ an ++ ns ++ ar, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (ho : ∀o, opt = some o → o.options = [])
    (hs : Dns.SenderRules ⟨h, qs, an, ns, ar.map .rr ++ opt.toList.map .opt⟩) :
    ∃ bytes, Dns.FullEncoding ⟨h, qs, an, ns, ar.map .rr ++ opt.toList.map .opt⟩ bytes := by
  let m : Dns.Message := ⟨h, qs, an, ns, ar.map .rr ++ opt.toList.map .opt⟩
  by_cases hover : Dns.HeaderCountOverflow m
  · exact ⟨[], Or.inr ⟨countOverflow_unencodable hover, rfl⟩⟩
  · have hbounds : qs.length < 2^16 ∧ an.length < 2^16 ∧
        ns.length < 2^16 ∧ ar.length + opt.toList.length < 2^16 := by
      simp only [Dns.HeaderCountOverflow, m, List.length_append, List.length_map] at hover
      omega
    obtain ⟨hq,ha,hn,hr⟩ := hbounds
    exact ⟨flatOptMessage h qs an ns ar opt,
      Or.inl (optMessage_encodes h qs an ns ar opt hqs hrs ho hq ha hn hr hs)⟩

#print axioms optMessage_fullEncoding

end DnsEngine.Interface
