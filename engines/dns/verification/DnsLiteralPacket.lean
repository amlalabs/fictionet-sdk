import DnsLiteralHeader
import DnsLiteralMessage

namespace DnsEngine.Interface

theorem plainRRs_map_rr (rs : List Dns.RR) : Dns.plainRRs (rs.map .rr) = .ok rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, Dns.plainRRs, ih, bind, Except.bind, pure, Except.pure]

theorem optCount_map_rr (rs : List Dns.RR) : Dns.optCount (rs.map .rr) = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs _ => simp [Dns.optCount]

def flatOrdinaryMessage (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR) : Dns.Bytes :=
  flatHeader h qs.length an.length ns.length ar.length ++ qs.flatMap flatQuestion ++
    an.flatMap flatRR ++ ns.flatMap flatRR ++ ar.flatMap flatRR

theorem flatOrdinaryMessage_length (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR) :
    (flatOrdinaryMessage h qs an ns ar).length = 12 + (qs.flatMap flatQuestion).length +
      (an.flatMap flatRR).length + (ns.flatMap flatRR).length + (ar.flatMap flatRR).length := by
  simp only [flatOrdinaryMessage, List.length_append, flatHeader_length]

theorem flatQuestion_bound (q : Dns.Question) (hq : q.qname.Valid) : (flatQuestion q).length ≤ 259 := by
  rw [flatQuestion_length, name_flat_length]
  exact Nat.add_le_add_right hq.2 4

theorem flatOrdinaryMessage_minimum_bound (h : Dns.Header) (qs : List Dns.Question)
    (hqs : ∀q ∈ qs, q.qname.Valid) (hq : qs.length ≤ 1) :
    (flatOrdinaryMessage h qs [] [] []).length ≤ 271 := by
  cases qs with
  | nil => simp [flatOrdinaryMessage_length]
  | cons q qs =>
    have hempty : qs = [] := by cases qs <;> simp_all
    subst qs
    have hb := flatQuestion_bound q (hqs q List.mem_cons_self)
    simp only [flatOrdinaryMessage_length, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_nil, Nat.add_zero]
    omega

theorem ordinaryMessage_decode (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (hqs : ∀q ∈ qs, q.qname.Valid)
    (hrs : ∀r ∈ an ++ ns ++ ar, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (hqd : qs.length < 2^16) (han : an.length < 2^16)
    (hns : ns.length < 2^16) (har : ar.length < 2^16) :
    Dns.decode (flatOrdinaryMessage h qs an ns ar) =
      .ok ⟨h, qs, an, ns, ar.map .rr⟩ := by
  let header := flatHeader h qs.length an.length ns.length ar.length
  let msg := flatOrdinaryMessage h qs an ns ar
  obtain ⟨qentries, hq, _⟩ := flatQuestions_correct qs hqs header
    (an.flatMap flatRR ++ ns.flatMap flatRR ++ ar.flatMap flatRR) []
  obtain ⟨aentries, ha, _⟩ := flatRRs_correct an
    (fun r hr => hrs r (List.mem_append_left _ (List.mem_append_left _ hr)))
    (header ++ qs.flatMap flatQuestion) (ns.flatMap flatRR ++ ar.flatMap flatRR) qentries
  obtain ⟨nentries, hn, _⟩ := flatRRs_correct ns
    (fun r hr => hrs r (List.mem_append_left _ (List.mem_append_right _ hr)))
    (header ++ qs.flatMap flatQuestion ++ an.flatMap flatRR) (ar.flatMap flatRR) aentries
  obtain ⟨rentries, hr, _⟩ := flatRRs_correct ar
    (fun r hr => hrs r (List.mem_append_right _ hr))
    (header ++ qs.flatMap flatQuestion ++ an.flatMap flatRR ++ ns.flatMap flatRR) [] nentries
  have hcounts := flatHeader_counts h ⟨qs.length,hqd⟩ ⟨an.length,han⟩ ⟨ns.length,hns⟩ ⟨ar.length,har⟩
    (qs.flatMap flatQuestion ++ an.flatMap flatRR ++ ns.flatMap flatRR ++ ar.flatMap flatRR)
  have hheader := decodeHeader_flat h qs.length an.length ns.length ar.length
    (qs.flatMap flatQuestion ++ an.flatMap flatRR ++ ns.flatMap flatRR ++ ar.flatMap flatRR)
  have hlen : 12 ≤ msg.length := by
    simp only [msg, flatOrdinaryMessage, List.length_append, flatHeader_length]
    omega
  simp only [List.append_assoc, header, List.length_append, flatHeader_length, Nat.add_assoc] at hq ha hn hr
  simp only [List.append_nil] at hr
  have hcounts' : Dns.be16 msg 4 = qs.length ∧ Dns.be16 msg 6 = an.length ∧
      Dns.be16 msg 8 = ns.length ∧ Dns.be16 msg 10 = ar.length := by
    simpa only [msg, flatOrdinaryMessage, List.append_assoc] using hcounts
  change Dns.decodeWith false msg = _
  simp only [Dns.decodeWith, ite_eq_right (Nat.not_lt.mpr hlen)]
  rcases hcounts' with ⟨hqd', han', hns', har'⟩
  simp only [hqd', han', hns', har']
  simp only [msg, flatOrdinaryMessage, List.append_assoc] at hq ha hn hr hheader ⊢
  simp only [hq, ha, hn, hr, plainRRs_map_rr, optCount_map_rr, bind, Except.bind]
  simp [List.length_append, flatHeader_length, hheader, pure, Except.pure]

theorem ordinaryMessage_spelling (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (hqs : ∀q ∈ qs, q.qname.Valid)
    (hrs : ∀r ∈ an ++ ns ++ ar, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt) :
    Dns.Message.literalSpelling ⟨h, qs, an, ns, ar.map .rr⟩
      (flatOrdinaryMessage h qs an ns ar) = true := by
  let header := flatHeader h qs.length an.length ns.length ar.length
  obtain ⟨qentries, _, hq⟩ := flatQuestions_correct qs hqs header
    (an.flatMap flatRR ++ ns.flatMap flatRR ++ ar.flatMap flatRR) []
  obtain ⟨_, _, hr⟩ := flatRRs_correct (an ++ ns ++ ar) hrs
    (header ++ qs.flatMap flatQuestion) [] qentries
  simp only [header, flatHeader_length, List.append_assoc] at hq
  simp only [Dns.Message.literalSpelling, flatOrdinaryMessage, List.append_assoc, hq]
  simpa only [header, List.map_append, List.flatMap_append, List.append_nil, List.append_assoc,
    List.length_append, flatHeader_length] using hr

theorem ordinaryMessage_encodes (h : Dns.Header) (qs : List Dns.Question) (an ns ar : List Dns.RR)
    (hqs : ∀q ∈ qs, q.qname.Valid)
    (hrs : ∀r ∈ an ++ ns ++ ar, r.name.Valid ∧ RDataOnLoad r ∧ r.type.val ≠ Dns.RRType.opt)
    (hqd : qs.length < 2^16) (han : an.length < 2^16)
    (hns : ns.length < 2^16) (har : ar.length < 2^16)
    (hs : Dns.SenderRules ⟨h, qs, an, ns, ar.map .rr⟩) :
    Dns.Encodes ⟨h, qs, an, ns, ar.map .rr⟩ (flatOrdinaryMessage h qs an ns ar) := by
  exact ⟨⟨_, ordinaryMessage_decode h qs an ns ar hqs hrs hqd han hns har, rfl⟩,
    ordinaryMessage_spelling h qs an ns ar hqs hrs, hs⟩

#print axioms ordinaryMessage_spelling
#print axioms ordinaryMessage_encodes
#print axioms flatOrdinaryMessage_length
#print axioms flatQuestion_bound
#print axioms flatOrdinaryMessage_minimum_bound
#print axioms plainRRs_map_rr
#print axioms optCount_map_rr
#print axioms ordinaryMessage_decode

end DnsEngine.Interface
